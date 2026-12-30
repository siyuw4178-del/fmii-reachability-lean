import ILR.Bounds.Cut

namespace ILR.Joint.Free
variable {n i j a b x y p q : Nat} {u v w z : Fin n}
         {G : Graph n} {U : Support n} {L S : List (Fin n)}

def ReturnAt (G : Graph n) (S : List (Fin n)) (a b : Nat) :=
  ∃ u∈S, Walk G (single u) a b u

theorem pull_loop (g : Combo (ReturnAt G (w::S)) i j) :
    ∃ p q a b, Combo (ReturnAt G S) p q ∧ Walk G (single w) a b w ∧
     i=p+a ∧ j=q+b := by
  induction g with
  | zero => exact ⟨0,0,0,0,.zero,self _ _,rfl,rfl⟩
  | @step i j r s _ h ih =>
    obtain ⟨p,q,a,b,c,e,rfl,rfl⟩ := ih
    obtain ⟨u,mem,f⟩ := h
    rcases List.mem_cons.mp mem with eq|mem
    · subst u
      exact ⟨_,_,_,_,c,join e f,by omega,by omega⟩
    · have g : ReturnAt G S r s := ⟨u,mem,f⟩
      exact ⟨_,_,_,_,c.step g,e,by omega,by omega⟩

/-- Reach a common position after freely adding closed walks based at
    any of the registered anchors. The prefix is an existence property;
    no order of insertion must be fixed in advance. -/
def Pump (G : Graph n) (U : Support n) (S : List (Fin n)) (x y : Nat) (u : Fin n) :=
  ∀ i j, Combo (ReturnAt G S) i j → Walk G U (x+i) (y+j) u

theorem Pump.append (f : Pump G U S x y u) (g : Walk G (single u) p q v) :
    Pump G U S (x+p) (y+q) v := by
  intro i j w
  rw [Nat.add_right_comm x p i,Nat.add_right_comm y q j]
  exact join (f i j w) g

theorem Pump.register (f : Pump G U S x y u) : Pump G U (u::S) x y u := by
  intro i j w
  obtain ⟨p,q,a,b,c,e,rfl,rfl⟩ := pull_loop w
  rw [← Nat.add_assoc,← Nat.add_assoc]
  exact join (f p q c) e

theorem start_pump (G : Graph n) (h : U u = true) : Pump G U [u] 0 0 u := by
  apply Pump.register
  intro i j g
  cases g with
  | zero => exact .start h
  | step _ e => obtain ⟨t,mem,_⟩ := e; simp at mem


theorem from_cycles (h : Cycles G S i j) : ReturnAt G S i j := by
  obtain ⟨u,mem,g⟩ := h
  exact ⟨u,mem,g.walk⟩

variable {t : Nat}

/-- Keep the order of the anchors, not just the ability to pump them.
    The active suffix has a return path to the latest anchor through
    its earlier registration. Thus it lies in a single SCC. -/
def Route (G : Graph n) (U : Support n) (t x y : Nat) (v : Fin n) :=
  ∃ (S : List (Fin n)) (u : Fin n) (r s a b p q : Nat) (L : List (Fin n)),
    S.Nodup ∧ r+s+t ≤ t*S.length ∧ Pump G U S r s u ∧
    Combo (Cycles G S) a b ∧ Trace G u p q v L ∧ L.Nodup ∧ L⊆S ∧
    x = r+a+p ∧ y = s+b+q ∧ Chain G S ∧ (∀ z∈S, Path G z u)

theorem Route.start (G : Graph n) (h : U u = true) : Route G U t 0 0 u := by
  refine ⟨[u],u,0,0,0,0,0,0,[u],by simp,by simp,start_pump G h,.zero,
    .start,by simp,fun _ h => h,rfl,rfl,?_,?_⟩
  · simp [Chain,Path.refl]
  · simp [Path.refl]

theorem Route.advance (sc : SCCBound G t) (f : Route G U t x y v) (e : Edge G v w i j) :
    Route G U t (x+i) (y+j) w := by
  obtain ⟨S,u,r,s,a,b,p,q,L,nd,len,pump,g,tr,ndL,sub,hx,hy,ch,back⟩ := f
  have sl := tr.local_length ndL sc (fun z h => back z (sub h))
  have l := e.length
  by_cases mem : w∈L
  · obtain ⟨i',j',x',y',K,M,h,nd',sk,z,zm,_,ep,eq⟩ := tr.both ndL mem
    have lp : Cycles G S (x'+i) (y'+j) :=
      ⟨w,sub mem,_,_,_,_,_,_,z,zm,e,rfl,rfl⟩
    exact ⟨_,_,_,_,_,_,_,_,_,nd,len,pump,g.step lp,h,nd',
      List.Subset.trans sk sub,by omega,by omega,ch,back⟩
  by_cases old : w∈S
  · have keep : w::L ⊆ S := by
      intro z o
      rcases List.mem_cons.mp o with eq|m
      · exact eq.symm ▸ old
      · exact sub m
    exact ⟨_,_,_,_,_,_,_,_,_,nd,len,pump,g,tr.step e,List.nodup_cons.mpr ⟨mem,ndL⟩,
      keep,by omega,by omega,ch,back⟩
  · have h := (pump.append (e.append tr.walk)).register
    have keep : [w] ⊆ w::S := by
      intro z o; have eq : z=w := by simpa using o
      exact List.mem_cons.mpr (Or.inl eq)
    have nxt : ∀ z∈w::S, Path G z w := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact Path.refl _ _
      exact (back z hz).trans ⟨_,_,e.append tr.walk⟩
    have chain : Chain G (w::S) := by
      intro z hz z' hz'
      rcases List.mem_cons.mp hz with rfl|za
      · exact Or.inr (nxt _ hz')
      rcases List.mem_cons.mp hz' with rfl|zb
      · exact Or.inl (nxt _ hz)
      exact ch _ za _ zb
    have g' : Combo (Cycles G (w::S)) a b := by
      apply g.mono
      rintro _ _ ⟨z,mem,c⟩
      exact ⟨z,List.mem_cons_of_mem w mem,c⟩
    refine ⟨_,_,_,_,_,_,0,0,_,List.nodup_cons.mpr ⟨old,nd⟩,?_,h,g',.start,
      by simp,keep,by omega,by omega,chain,nxt⟩
    rw [List.length_cons,Nat.mul_succ]
    omega

theorem route (sc : SCCBound G t) (g : Walk G U x y v) : Route G U t x y v := by
  induction g with
  | start e => exact .start _ e
  | red _ e ih => exact ih.advance sc (.red e)
  | blue _ e ih => exact ih.advance sc (.blue e)

theorem short_route (sc : SCCBound G t) (g : Walk G U x y v) :
    ∃ r s i j S, r+s+1≤t*n ∧ x=r+i ∧ y=s+j ∧ Combo (Cycles G S) i j ∧
      Pump G U S r s v ∧ Chain G S := by
  obtain ⟨S,u,r,s,a,b,p,q,L,nd,len,pump,c,tr,ndL,sub,hx,hy,ch,back⟩ := route sc g
  have := Nat.mul_le_mul_left t (size nd)
  have := tr.local_length ndL sc (fun z h => back z (sub h))
  exact ⟨r+p,s+q,a,b,S,by omega,by omega,by omega,c,pump.append tr.walk,ch⟩

theorem colored_route (sc : SCCBound G t) {A : InputSupport n} (g : InputWalk G A x y v) :
    ∃ r s i j S, r+s≤t*n ∧ x=r+i ∧ y=s+j ∧ Combo (Cycles G S) i j ∧
     Chain G S ∧ (∀ a b, Combo (ReturnAt G S) a b → InputWalk G A (r+a) (s+b) v) := by
  cases g with
  | red f =>
    obtain ⟨r,s,i,j,S,cap,hx,hy,c,pump,ch⟩ := short_route sc f
    refine ⟨r+1,s,i,j,S,by omega,by omega,hy,c,ch,?_⟩
    intro a b h
    rw [Nat.add_right_comm r 1 a]
    exact .red (pump a b h)
  | blue f =>
    obtain ⟨r,s,i,j,S,cap,hx,hy,c,pump,ch⟩ := short_route sc f
    refine ⟨r,s+1,i,j,S,by omega,hx,by omega,c,ch,?_⟩
    intro a b h
    rw [Nat.add_right_comm s 1 b]
    exact .blue (pump a b h)

end ILR.Joint.Free
