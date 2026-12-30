import ILR.Bounds.SmallPoint

namespace ILR.Joint
variable {n C a b c d x y i j p q P : Nat} {α β X Y : Int}

/-- Matching all bounded integer tests and retaining both residues. -/
structure Signature (n D P x y i j : Nat) : Prop where
  red : x % P = i % P
  blue : y % P = j % P
  signs : ∀ α β d : Int, (-(n:Int) ≤ α ∧ α ≤ n) → (-(n:Int) ≤ β ∧ β ≤ n) →
    (-(D:Int) ≤ d ∧ d ≤ D) →
    (form α β x y ≤ d ↔ form α β i j ≤ d) ∧
    (d ≤ form α β x y ↔ d ≤ form α β i j)

theorem form_bound (ha : -(n:Int) ≤ α ∧ α ≤ n) (hb : -(n:Int) ≤ β ∧ β ≤ n)
    (hx : x ≤ P) (hy : y ≤ P) :
    -(2*(n:Int)*P) ≤ form α β x y ∧ form α β x y ≤ 2*(n:Int)*P := by
  have b : ∀ A : Int, ∀ r : Nat, -(n:Int) ≤ A ∧ A ≤ n → r ≤ P →
      -((n:Int)*P) ≤ A*r ∧ A*r ≤ (n:Int)*P := by
    intro A r z h
    have u := Int.mul_le_mul_of_nonneg_right z.1 (show 0 ≤ (r:Int) by omega)
    have v := Int.mul_le_mul_of_nonneg_right z.2 (show 0 ≤ (r:Int) by omega)
    have w := Int.mul_le_mul_of_nonneg_left (show (r:Int) ≤ P by omega)
      (show 0 ≤ (n:Int) by omega)
    rw [Int.neg_mul] at u
    omega
  have := b α x ha hx
  have := b β y hb hy
  rw [Int.mul_assoc]
  unfold form
  omega

theorem lift (α β : Int) (x y P i j : Nat) :
    form α β (x+P*i) (y+P*j) = form α β x y + P*form α β i j := by
  simp only [form,Int.ofNat_add,Int.ofNat_mul,Int.mul_add]
  rw [Int.mul_left_comm α (P:Int), Int.mul_left_comm β (P:Int)]
  omega

/-- C need not depend on P: both coordinates in the residue square
    cost at most 2nP. Strict saturation protects equality as well. -/
theorem lift_stable {D : Nat} {d r : Int} (hp : 0<P)
    (hC : D+2*n < C) (hd : -(D:Int) ≤ d ∧ d ≤ D)
    (hr : -(2*(n:Int)*P) ≤ r ∧ r ≤ 2*(n:Int)*P)
    (s : Stable C X Y) :
    (r+P*X ≤ d ↔ r+P*Y ≤ d) ∧ (d ≤ r+P*X ↔ d ≤ r+P*Y) := by
  have big : (D:Int)+2*n*P < (P:Int)*C := by
    have z := Nat.mul_le_mul_right P (show D+2*n+1 ≤ C by omega)
    rw [Nat.add_mul,Nat.add_mul,Nat.one_mul,Nat.mul_comm C,Nat.mul_assoc 2 n P] at z
    have w := Nat.mul_le_mul_left D (show 1 ≤ P by omega)
    rw [Nat.mul_one] at w
    rw [← Int.ofNat_mul,Int.mul_assoc,← Int.ofNat_mul]
    omega
  rcases s with rfl | ⟨h,g⟩ | ⟨h,g⟩
  · simp
  · have := Int.mul_le_mul_of_nonneg_left h (show 0 ≤ (P:Int) by omega)
    have := Int.mul_le_mul_of_nonneg_left g (show 0 ≤ (P:Int) by omega)
    omega
  · have u := Int.mul_le_mul_of_nonneg_left h (show 0 ≤ (P:Int) by omega)
    have v := Int.mul_le_mul_of_nonneg_left g (show 0 ≤ (P:Int) by omega)
    rw [Int.mul_neg] at u v
    omega

def horizon (n C P : Nat) := 2*P*(2*n*C+1)

theorem representative {D : Nat} (hn : 0<n) (hp : 0<P) (hC : D+2*n < C) (x y : Nat) :
    ∃ i j, i ≤ x ∧ j ≤ y ∧ i+j ≤ horizon n C P ∧ Signature n D P x y i j := by
  let r := x%P
  let s := y%P
  have hr : r<P := Nat.mod_lt _ hp
  have hs : s<P := Nat.mod_lt _ hp
  have ex : x = r+P*(x/P) := by rw [Nat.add_comm,Nat.div_add_mod]
  have ey : y = s+P*(y/P) := by rw [Nat.add_comm,Nat.div_add_mod]
  obtain ⟨i,j,ir,jr,ix,jy,h⟩ := compress hn C (x/P) (y/P)
  have := Nat.mul_le_mul_left P ix
  have := Nat.mul_le_mul_left P jy
  have := Nat.mul_le_mul_left P ir
  have := Nat.mul_le_mul_left P jr
  refine ⟨r+P*i,s+P*j,by omega,by omega,?_,?_,?_,?_⟩
  · rw [horizon,Nat.mul_assoc, Nat.mul_succ P]
    omega
  · rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]
  · rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hs]
  · intro α β d ha hb hd
    rw [ex,ey,lift,lift]
    exact lift_stable hp hC hd (form_bound ha hb (by omega) (by omega)) (h _ _ ha hb)

end ILR.Joint
