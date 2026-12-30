import ILR.Bounds.SerialScale

namespace ILR.Joint.Rooted

variable {n i j k t : Nat} {G : Graph n} {U : InputSupport n} {p q : Fin n}

def arc (edge : Fin n → Fin n → Bool) (start : Support n) :
    Fin (n+1) → Fin (n+1) → Bool :=
  Fin.cases (Fin.cases false start) (fun p => Fin.cases false (edge p))

def net (G : Graph n) (U : InputSupport n) : Graph (n+1) :=
  ⟨arc G.red U.red,arc G.blue U.blue⟩

def pin (n : Nat) : InputSupport (n+1) := ⟨single 0,empty⟩
def ports (n : Nat) : Inputs (n+1) 1 := fun _ => pin n

def Trace (G : Graph n) (U : InputSupport n) (i j : Nat) : Fin (n+1) → Prop :=
  Fin.cases (i=0 ∧ j=0) (fun p => InputWalk G U i j p)

theorem to_trace {w : Fin (n+1)}
    (u : Walk (net G U) (single 0) i j w) :
    Trace G U i j w := by
  induction u with
  | @start w e =>
    have h : w=0 := by simpa [single] using e
    simp [h,Trace]
  | @red i j v w _ e ih =>
    cases w using Fin.cases <;> cases v using Fin.cases <;>
      simp only [net,arc,Trace,Fin.cases_zero,Fin.cases_succ,Bool.false_eq_true] at e ih ⊢
    · obtain ⟨rfl,rfl⟩ := ih
      exact .red (.start e)
    exact Bridge.append_edge ih (.red e)
  | @blue i j v w _ e ih =>
    cases w using Fin.cases <;> cases v using Fin.cases <;>
      simp only [net,arc,Trace,Fin.cases_zero,Fin.cases_succ,Bool.false_eq_true] at e ih ⊢
    · obtain ⟨rfl,rfl⟩ := ih
      exact .blue (.start e)
    exact Bridge.append_edge ih (.blue e)

theorem grow {S : Support n} {a b : Nat} (v : Walk G S i j p)
    (e : ∀ p, S p=true → Walk (net G U) (single 0) a b p.succ) :
    Walk (net G U) (single 0) (i+a) (j+b) p.succ := by
  induction v with
  | start h => simpa using e _ h
  | red _ h ih =>
    rw [Nat.add_right_comm _ 1]
    exact .red ih (by simp [net,arc,h])
  | blue _ h ih =>
    rw [Nat.add_right_comm _ 1]
    exact .blue ih (by simp [net,arc,h])

theorem extend (g : InputWalk G U i j p) :
    Walk (net G U) (single 0) i j p.succ := by
  cases g with
  | red v => exact grow (a:=1) (b:=0) v (fun p e =>
      .red (.start (v:=0) (by simp [single])) (by simp [net,arc,e]))
  | blue v => exact grow (a:=0) (b:=1) v (fun p e =>
      .blue (.start (v:=0) (by simp [single])) (by simp [net,arc,e]))

theorem pin_walk {w : Fin (n+1)} (v : InputWalk (net G U) (pin n) i j w) :
    ∃ a, i=a+1 ∧ Trace G U a j w := by
  cases v with
  | red g => exact ⟨_,rfl,to_trace g⟩
  | blue g =>
    have f : ∀ {i j w}, Walk (net G U) empty i j w → False := by
      intro i j w v
      induction v with
      | start h => simp [empty] at h
      | red _ _ ih | blue _ _ ih => exact ih
    exact False.elim (f g)

theorem hit_iff :
    inputSet (net G U) (pin n) (i+1) j p.succ=true ↔ inputSet G U i j p=true := by
  rw [inputSet_iff_walk,inputSet_iff_walk]
  constructor
  · intro h
    obtain ⟨a,g,v⟩ := pin_walk h
    rw [Nat.succ.inj g]
    simpa [Trace] using v
  exact fun h => .red (extend h)

theorem point (g : IsPoint (inputSet G U i j) p) :
    IsPoint (inputSet (net G U) (pin n) (i+1) j) p.succ := by
  intro w
  cases w using Fin.cases with
  | zero =>
    have e : inputSet (net G U) (pin n) (i+1) j 0≠true := by
      intro h
      obtain ⟨a,u,v⟩ := pin_walk (inputWalk_complete _ _ _ _ _ h)
      simp [Trace] at v
      have h0 := g.hit
      rw [show i=0 by omega,v.2] at h0
      simp [inputSet,empty] at h0
    simp [single,e,Ne.symm (Fin.succ_ne_zero p)]
  | succ w =>
    apply Bool.eq_iff_iff.mpr
    rw [hit_iff,g w]
    simp [single]

theorem old (h : IsPoint (inputSet (net G U) (pin n) i j) p.succ) :
    ∃ a, i=a+1 ∧ IsPoint (inputSet G U a j) p := by
  obtain ⟨a,rfl,_⟩ := pin_walk (inputWalk_complete _ _ _ _ _ h.hit)
  refine ⟨a,rfl,?_⟩
  intro v
  apply Bool.eq_iff_iff.mpr
  rw [←hit_iff,h _]
  simp [single]

theorem positive {p : Fin n} (h : IsPoint (inputSet G U i j) p) : 0<i+j := by
  cases inputWalk_complete _ _ _ _ _ h.hit <;> omega

theorem forward (h : IsReachableIn G (fun _ : Fin 1 => U) t) :
    IsReachableIn (net G U) (ports n) (t+1) := by
  refine ⟨by omega,?_⟩
  intro w
  cases w using Fin.cases with
  | zero => exact ⟨0,⟨1,by omega⟩,⟨0,by omega⟩,by simp,by simp,by intro v;rfl⟩
  | succ p =>
    obtain ⟨_,i,j,g,h,e⟩ := h.2 p
    exact ⟨0,⟨i.val+1,by omega⟩,⟨j.val,by omega⟩,by dsimp;omega,by dsimp;omega,point e⟩

theorem reverse (hp : 0<n) (h : IsReachableIn (net G U) (ports n) t) :
    IsReachableIn G (fun _ : Fin 1 => U) (t-1) := by
  constructor
  · obtain ⟨_,i,j,_,h,e⟩ := h.2 (⟨0,hp⟩ : Fin n).succ
    obtain ⟨a,w,g⟩ := old (U:=U) e
    have := positive g
    omega
  intro p
  obtain ⟨_,i,j,_,h,e⟩ := h.2 p.succ
  obtain ⟨a,w,g⟩ := old (U:=U) e
  exact ⟨0,⟨a,by omega⟩,⟨j.val,by omega⟩,positive g,by dsimp;omega,g⟩

theorem shift (hp : 0<n) (I : Inputs n 1) :
    IsReachableIn (net G (I 0)) (ports n) (t+1) ↔ IsReachableIn G I t := by
  have e : (fun _ : Fin 1 => I 0)=I :=
    funext fun v => congrArg I (Fin.ext (by omega : (0 : Fin 1).val=v.val))
  constructor
  · intro h;simpa [e] using reverse hp h
  intro h
  apply forward
  rwa [e]

end ILR.Joint.Rooted
