import ILR.Bounds.SuperCut

namespace ILR.Joint.Residue
open Free Bridge Spectrum
variable {a b c d i j k l n m x y r s t p q Y : Nat} {A B : Row} {L : List Nat}

theorem gain_large (h : 2^(2^(q*q+5)) ≤ n) : q ≤ gain n := by
  have t : 0<n := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) h
  have u := (Nat.le_log2 (by omega : n≠0)).mpr h
  have w : 0<n.log2 := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) u
  have z := (Nat.le_log2 (by omega : n.log2≠0)).mpr u
  exact sqrt_at_least (by omega : q*q≤n.log2.log2-5)

/-- Explicit payment of the two edge losses in the constructive graph lower bound. -/
theorem transfer (h : threshold 8 ≤ k)
    (g : cutValue k ≤ t*overhead k (cubeRoot k)) :
    2^(gain k*k/576) ≤ t := by
  have c : cutValue k ≤ t^(1+1) := by
    refine bridge_cancel 1 (cut_pos _) (by simpa using g) ?_
    have v := overhead_power (Nat.le_refl k) (cube_spec k).2
    have u := Nat.mul_le_mul v v
    rw [← Nat.pow_add, show 4*square (cubeRoot k)+4*square (cubeRoot k)=8*square (cubeRoot k)
      by omega] at u
    exact Nat.le_trans u (absorb_large 8 h)
  have e : (2^(gain k*k/576))^(1+1) ≤ t^(1+1) := by
    apply Nat.le_trans _ (Nat.le_trans (super_cut k) c)
    rw [←Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact Nat.le_of_not_lt (fun f => Nat.not_lt_of_le e (Nat.pow_lt_pow_left f (by decide)))

def baseThreshold (B : Nat) := 20*(threshold 8 + 2^(2^((12096*B)*(12096*B)+5)))

theorem base_exceeded (B : Nat) (e : baseThreshold B ≤ n) :
    threshold 8 ≤ (n+4)/20 ∧
    B^n < 2^(gain ((n+4)/20)*((n+4)/20)/576) := by
  let k := (n+4)/20
  have f : 20 ≤ threshold 8 := by decide
  have g : 0 < 2^(2^((12096*B)*(12096*B)+5)) := Nat.pow_pos (by decide)
  unfold baseThreshold at e
  have h : threshold 8 ≤ k := by unfold k;omega
  have s : 12096*B ≤ gain k := gain_large (by unfold k;omega)
  have p : 0<n := by omega
  have w : n≤21*k := by unfold k at *; omega
  have u := Nat.mul_le_mul_left B w
  rw [Nat.mul_left_comm B 21] at u
  have r := Nat.mul_le_mul_right k s
  rw [Nat.mul_assoc] at r
  have t : B*n ≤ gain k*k/576 := by omega
  have l := Nat.pow_lt_pow_left (Nat.lt_two_pow_self (n:=B)) (show n≠0 by omega)
  rw [←Nat.pow_mul] at l
  exact ⟨h,Nat.lt_of_lt_of_le l (Nat.pow_le_pow_right (by decide) t)⟩

end ILR.Joint.Residue
