import ILR.Bounds.EdgeMotion

namespace ILR.Joint.Free
variable {n m t P Q D i j x y : Nat} {G : Graph n} {A : InputSupport n}
         {v : Fin n} {U : Inputs n m} {S : List (Fin n)}

/-- A point-dependent cut for every target state and input at once. -/
structure EdgePaid (G : Graph n) (t D P x y : Nat) : Prop where
  pos : 0<P
  one : ∀ u a b, Circuit G u a b → Strip D a b x y → Weld G t P u a b
  two : ∀ u v a b c d, Circuit G u a b → Circuit G v c d →
    (Path G u v ∨ Path G v u) → 0<det a b c d → Cross D a b c d x y → Assist G P u v

theorem EdgePaid.move (md : EdgePaid G t D P x y) (sc : SCCBound G t)
    (sig : Signature t D Q x y i j) : EdgePaid G t D P i j := by
  refine ⟨md.pos,?_,?_⟩
  · intro u a b h z
    exact md.one u a b h ((sig.strip (h.size sc).2).mpr z)
  · intro u v a b c d h g le hp z
    exact md.two u v a b c d h g le hp ((sig.cross (h.size sc).2 (g.size sc).2).mpr z)

theorem edge_combo {F : Nat → Nat → Prop} {r s : Nat} (g : Combo (Cycles G S) x y)
    (sc : SCCBound G t) (ht : 0<t) (pay : EdgePaid G t (barrier n t) P (r+x) (s+y))
    (ch : Chain G S) (hr : r+s≤t*n) (safe : ∀ i j, Combo (ReturnAt G S) i j → F (r+i) (s+j))
    (sig : Signature t (barrier n t) P (r+x) (s+y) i j) (diff : ¬(r+x=i ∧ s+y=j)) : F i j := by
  have ok := fun p q (h : Cycles G S p q) => h.length sc
  unfold barrier at sig pay
  by_cases ne : ∃ p q, Cycles G S p q
  · obtain ⟨p,q,z⟩ := ne
    obtain ⟨a,b,c,d,u,v,f⟩ := extremes ok z
    obtain ⟨up,un⟩ := ok _ _ u
    obtain ⟨vp,vn⟩ := ok _ _ v
    have small := fun p q h => (ok p q h).2
    have de := (f _ _ v).1
    by_cases pos : 0 < det a b c d
    · have le := Nat.mul_le_mul (show a≤t by omega) (show d≤t by omega)
      have dt : (det a b c d).toNat ≤ t*t := by
        unfold det; rw [← Int.ofNat_mul,← Int.ofNat_mul]; omega
      obtain ⟨e,l,k,h,res,cap,eq,eq'⟩ :=
        g.rest small (positive_frame f pos) (by omega) dt
      obtain ⟨w,wm,cu⟩ := u
      obtain ⟨w',wm',cv⟩ := v
      obtain ⟨p',q',detour,rfl,rfl⟩ := welded_pair (r:=r+e) (s:=s+l) sc sig diff wm wm'
        cu cv (by omega) pos (pay.one _ _ _ cu) (pay.one _ _ _ cv)
        (pay.two _ _ _ _ _ _ cu cv (ch w wm w' wm') pos) ⟨k,h,by omega,by omega⟩
      simpa only [Nat.add_assoc] using safe _ _ ((res.mono (fun _ _ z => from_cycles z)).add detour)
    · have le : t ≤ t*t := by simpa using Nat.mul_le_mul_left t (show 1≤t by omega)
      obtain ⟨e,l,k,h,res,cap,eq,eq'⟩ :=
        g.rest small (flat_frame f (by omega) vp) up (by omega)
      simp only [Nat.zero_mul,Nat.add_zero] at eq eq'
      obtain ⟨w,wm,cu⟩ := u
      have z : Strip (t*(t*n+excess t+toll t)) a b (r+x) (s+y) :=
        single_strip (r:=r+e) (s:=s+l) (by omega) un ⟨k,by omega,by omega⟩
      have pos : 0<form 1 1 a b := by simp [form];omega
      have zero : form 1 1 0 0=0 := by simp [form]
      obtain ⟨p,q,co,f,f'⟩ := glide (r:=r+e) (s:=s+l) (k:=k) (l:=0)
        sc sig diff (by omega) (by omega) pos zero wm cu (by omega) z (pay.one _ _ _ cu z)
          (by simp;omega) (by simp;omega)
      simp only [Nat.zero_mul,Nat.add_zero] at f f'
      subst i j
      simpa only [Nat.add_assoc] using safe _ _ ((res.mono (fun _ _ z => from_cycles z)).add co)
  · cases g with
    | zero =>
      obtain ⟨rfl,rfl⟩ := sig.base ht (by omega)
      exact safe _ _ .zero
    | step _ h => exact (ne ⟨_,_,h⟩).elim


theorem edge_move (sc : SCCBound G t) (ht : 0<t) (md : EdgePaid G t (barrier n t) P x y)
    (sig : Signature t (barrier n t) P x y i j)
    (diff : ¬(x=i ∧ y=j)) (w : InputWalk G A x y v) : InputWalk G A i j v := by
  obtain ⟨r,s,h,k,S,le,rfl,rfl,g,ch,f⟩ := colored_route sc w
  exact edge_combo (F := fun a b => InputWalk G A a b v) g sc ht md ch le f sig diff

/-- If two nonparallel strips are both active, the signature already pins the point. -/
def ParallelAt (G : Graph n) (D x y : Nat) :=
  ∀ u v a b c d, Circuit G u a b → Circuit G v c d →
    Strip D a b x y → Strip D c d x y → det a b c d = 0

theorem parallel_at (sc : SCCBound G t) (sig : Signature t D P x y i j)
    (diff : ¬(x=i ∧ y=j)) : ParallelAt G D x y := by
  intro u v a b c d cu cv sx sy
  have := (cu.size sc).2
  have := (cv.size sc).2
  have h := (sig.freeze (α:=-(b:Int)) (β:=a) (by omega) (by omega) sx).symm
  have g := (sig.freeze (α:=-(d:Int)) (β:=c) (by omega) (by omega) sy).symm
  have flip := flip_form c d x y
  rw [g,← flip_form] at flip
  by_cases p : 0 < det a b c d
  · exact (diff (pin h (by
      simp only [form,det,Int.neg_mul,Int.mul_neg,Int.mul_comm] at p ⊢;omega) flip)).elim
  by_cases q : det a b c d < 0
  · exact (diff (pin h (by
      simp only [form,det,Int.neg_mul,Int.mul_neg,Int.mul_comm] at q ⊢;omega) g)).elim
  omega

def EdgeBudget (G : Graph n) (t Q : Nat) :=
  0<Q ∧ ∀ x y, ParallelAt G (barrier n t) x y →
    ∃ P, P ≤ Q ∧ EdgePaid G t (barrier n t) P x y

theorem edge_endpoints (sc : SCCBound G t) (ht : 0<t) (b : EdgeBudget G t Q) (x y : Nat) :
    ∃ i j, i ≤ x ∧ j ≤ y ∧ i+j ≤ cap n t Q ∧
      ∀ (A : InputSupport n) (v : Fin n), InputWalk G A x y v ↔ InputWalk G A i j v := by
  by_cases ok : ParallelAt G (barrier n t) x y
  · obtain ⟨P,pq,md⟩ := b.2 x y ok
    obtain ⟨i,j,xi,yj,h,sig⟩ := clip_point ht md.pos (barrier n t) x y
    have le := Nat.mul_le_mul_left (4*t) (Nat.add_le_add_left pq (barrier n t))
    refine ⟨i,j,xi,yj,Nat.le_trans h le,fun _ _ => ?_⟩
    by_cases eq : x=i ∧ y=j
    · rw [eq.1,eq.2]
    exact ⟨edge_move sc ht md sig eq,edge_move sc ht (md.move sc sig) sig.symm (by omega)⟩
  obtain ⟨i,j,xi,yj,h,sig⟩ := clip_point ht b.1 (barrier n t) x y
  have eq := Classical.byContradiction fun diff => ok (parallel_at sc sig diff)
  exact ⟨i,j,xi,yj,h,by rw [eq.1,eq.2];simp⟩

theorem edge_compress (sc : SCCBound G t) (ht : 0<t) (b : EdgeBudget G t Q)
    (A : InputSupport n) : Surgery.Compressible G A (cap n t Q) := by
  intro x y s big pt
  obtain ⟨i,j,le,ly,small,e⟩ := edge_endpoints sc ht b x y
  have h := (e A s).mp (inputPoint_iff.mp pt).1
  refine ⟨i,j,le,ly,?_,by omega,h,fun v w => (e A v).mpr w⟩
  cases h <;> omega

theorem edge_bound (sc : SCCBound G t) (ht : 0<t) (b : EdgeBudget G t Q)
    (h : LocallyReachable G U) : IsReachableIn G U (cap n t Q) :=
  Surgery.bound (cap_pos ht b.1) (fun _ => edge_compress sc ht b _) h

theorem edge_iff (sc : SCCBound G t) (ht : 0<t) (b : EdgeBudget G t Q) (U : Inputs n m) :
    LocallyReachable G U ↔ IsReachableIn G U (cap n t Q) :=
  ⟨edge_bound sc ht b,fun h => ⟨_,h⟩⟩

end ILR.Joint.Free
