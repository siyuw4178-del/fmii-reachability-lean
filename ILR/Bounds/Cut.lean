import ILR.Bounds.CutCombo

namespace ILR.Joint
variable {n m t P Q D i j x y : Nat} {G : Graph n} {A : InputSupport n}
         {v : Fin n} {U : Inputs n m} {S : List (Fin n)}

/-- A point-dependent cut for every target state and input at once. -/
structure CutModulus (G : Graph n) (D P x y : Nat) : Prop where
  pos : 0<P
  one : ∀ u a b, Circuit G u a b → Strip D a b x y → Nat.gcd a b ∣ P
  two : ∀ u v a b c d, Circuit G u a b → Circuit G v c d →
    (Path G u v ∨ Path G v u) → 0<det a b c d → Cross D a b c d x y → PairMod P a b c d

theorem CutModulus.paid (h : CutModulus G D P x y) (ch : Chain G S) :
    CutPaid (Cycles G S) D P x y := by
  constructor
  · rintro a b ⟨u,_,g⟩
    exact h.one u a b g
  · rintro a b c d ⟨u,hu,g⟩ ⟨v,hv,f⟩ hp
    exact h.two u v a b c d g f (ch u hu v hv) hp

theorem CutModulus.move (md : CutModulus G D P x y) (sc : SCCBound G t)
    (sig : Signature t D Q x y i j) : CutModulus G D P i j := by
  refine ⟨md.pos,?_,?_⟩
  · intro u a b h z
    exact md.one u a b h ((sig.strip (h.size sc).2).mpr z)
  · intro u v a b c d h g le hp z
    exact md.two u v a b c d h g le hp ((sig.cross (h.size sc).2 (g.size sc).2).mpr z)

def margin (n t : Nat) := t*(t*n+excess t)

/-- DISTINCT points need NOT use the same modulus. -/
def CutBudget (G : Graph n) (t Q : Nat) :=
  ∀ x y, ∃ P, P ≤ Q ∧ CutModulus G (margin n t) P x y

/-- The cut test has a finite domain independent of the proposed modulus cap Q. -/
def FiniteCutBudget (G : Graph n) (t Q : Nat) :=
  ∀ x y, x+y ≤ structural n t 1 → ∃ P, P ≤ Q ∧ CutModulus G (margin n t) P x y

theorem finite_cut_iff (sc : SCCBound G t) (ht : 0<t) :
    FiniteCutBudget G t Q ↔ CutBudget G t Q := by
  refine ⟨?_,fun h x y _ => h x y⟩
  intro h x y
  obtain ⟨i,j,_,_,le,sig⟩ := clip_point ht (show 0<1 by decide) (margin n t) x y
  obtain ⟨P,p,md⟩ := h i j le
  exact ⟨P,p,md.move sc sig.symm⟩

theorem CutBudget.pos (b : CutBudget G t Q) : 0<Q := by
  obtain ⟨P,s,h⟩ := b 0 0
  exact Nat.lt_of_lt_of_le h.pos s

theorem Modulus.budget (m : Modulus G P) (t : Nat) : CutBudget G t P :=
  fun _ _ => ⟨P,Nat.le_refl _,m.pos,fun u a b h _ => m.one u a b h,
    fun u v a b c d h g le hp _ => m.two u v a b c d h g le hp⟩

theorem cut_move (sc : SCCBound G t) (ht : 0<t) (md : CutModulus G (margin n t) P x y)
    (sig : Signature t (margin n t) P x y i j)
    (w : InputWalk G A x y v) : InputWalk G A i j v := by
  obtain ⟨r,s,h,k,S,le,rfl,rfl,g,ch,f⟩ := colored_route sc w
  exact g.move_cut (F := fun a b => InputWalk G A a b v) ht
    (fun _ _ h => h.length sc) (md.paid ch) le f sig

theorem cut_endpoints (sc : SCCBound G t) (ht : 0<t) (b : CutBudget G t Q) (x y : Nat) :
    ∃ i j, i ≤ x ∧ j ≤ y ∧ i+j ≤ structural n t Q ∧
      ∀ (A : InputSupport n) (v : Fin n), InputWalk G A x y v ↔ InputWalk G A i j v := by
  obtain ⟨P,pq,md⟩ := b x y
  obtain ⟨i,j,xi,yj,h,sig⟩ := clip_point ht md.pos (margin n t) x y
  have le := Nat.mul_le_mul_left (4*t) (Nat.add_le_add_left pq (margin n t))
  exact ⟨i,j,xi,yj,Nat.le_trans h le,fun _ _ =>
    ⟨cut_move sc ht md sig,cut_move sc ht (md.move sc sig) sig.symm⟩⟩

theorem cut_compress (sc : SCCBound G t) (ht : 0<t) (b : CutBudget G t Q)
    (A : InputSupport n) : Surgery.Compressible G A (structural n t Q) := by
  intro x y s big pt
  obtain ⟨i,j,le,ly,small,e⟩ := cut_endpoints sc ht b x y
  have h := (e A s).mp (inputPoint_iff.mp pt).1
  refine ⟨i,j,le,ly,?_,by omega,h,fun v w => (e A v).mpr w⟩
  cases h <;> omega

theorem cut_bound (sc : SCCBound G t) (ht : 0<t) (b : CutBudget G t Q)
    (h : LocallyReachable G U) : IsReachableIn G U (structural n t Q) :=
  Surgery.bound (structural_pos ht b.pos) (fun _ => cut_compress sc ht b _) h

theorem cut_iff (sc : SCCBound G t) (ht : 0<t) (b : CutBudget G t Q) (U : Inputs n m) :
    LocallyReachable G U ↔ IsReachableIn G U (structural n t Q) :=
  ⟨cut_bound sc ht b,fun h => ⟨_,h⟩⟩

end ILR.Joint
