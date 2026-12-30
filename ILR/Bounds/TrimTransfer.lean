import ILR.Bounds.TrimScale

namespace ILR.Joint.Trim
open Free Bridge
variable {a b c d i j k l n m x y r s t p q Y K : Nat} {A B C D E : Row}
  {f : Nat × Nat → Nat × Nat → Nat}

theorem thin_cancel (r : Nat) (p : 0<n)
    (h : n≤m^a*b) (f : b^(r+1)≤n) : n^r≤m^(a*(r+1)) := by
  have u := Nat.pow_le_pow_left h (r+1)
  rw [Nat.mul_pow,←Nat.pow_mul,Nat.pow_succ n] at u
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans u (Nat.mul_le_mul_left _ f)) p

theorem thin_absorb (r : Nat) (g : threshold (a*r)≤n) :
    ((n+1)^(a*square (cubeRoot n)))^r ≤ cutValue n := by
  rw [←Nat.pow_mul,Nat.mul_right_comm a]
  exact absorb_large (a*r) g

set_option exponentiation.threshold 500 in
theorem transfer (hk : n < cube (k+1))
    (h : cutValue ((n+4)/20) ≤ m * (n+1)^(4*square k)) :
    cutValue n ≤ m^400 * (n+1)^(1752*square k) := by
  have r := Nat.le_trans (shrink20 hk) (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h _))
  rw [Nat.mul_pow,←Nat.pow_mul,Nat.mul_assoc,←Nat.pow_add] at r
  rw [Nat.mul_right_comm 4] at r
  exact Nat.le_trans r (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))

set_option exponentiation.threshold 500 in
theorem two_sided (r : Nat) (l : threshold (1752*(r+1)) ≤ n) (u : threshold (22*r) ≤ n)
    (lo : cutValue ((n+4)/20) ≤ m * (n+1)^(4*square (cubeRoot n)))
    (hi : m ≤ cutValue n * (n+1)^(9*square (cubeRoot n)+13)) :
    cutValue n^r ≤ m^(400*(r+1)) ∧ m^r ≤ cutValue n^(r+1) := by
  refine ⟨thin_cancel r (cut_pos n) (transfer (cube_spec n).2 lo) (thin_absorb _ l),?_⟩
  have z := Nat.pow_le_pow_left hi r
  rw [Nat.mul_pow] at z
  rw [Nat.pow_succ]
  apply Nat.le_trans z
  apply Nat.mul_le_mul_left
  have := square_len (cubeRoot n)
  exact Nat.le_trans (Nat.pow_le_pow_left
    (Nat.pow_le_pow_right (by omega) (by omega : 9*square (cubeRoot n)+13≤22*square (cubeRoot n))) _)
    (thin_absorb _ u)

end ILR.Joint.Trim
