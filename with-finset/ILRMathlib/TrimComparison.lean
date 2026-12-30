import ILRMathlib.ScaleComparison
import ILR.Bounds.TrimTransfer

namespace ILR.FMII.System
open ILR.Joint.Free ILR.Joint.Bridge
variable {n : Nat}

set_option exponentiation.threshold 500 in
/-- A sharper same-scale comparison for all dimensions n≥36. -/
theorem compare_trim (h : 36≤n) :
    cutValue n ≤ worst n ^ 400 * (n+1)^(1752*square (cubeRoot n)) ∧
    worst n ≤ cutValue n * (n+1)^(9*square (cubeRoot n)+13) := by
  obtain ⟨l,u⟩ := two_losses h
  exact ⟨ILR.Joint.Trim.transfer (cube_spec n).2 l,u⟩

def trimThreshold (r : Nat) := max 36 (max (threshold (1752*(r+1))) (threshold (22*r)))

set_option exponentiation.threshold 500 in
theorem trim_ratios (r : Nat) (hn : trimThreshold r ≤ n) :
    cutValue n ^ r ≤ worst n ^ (400*(r+1)) ∧ worst n ^ r ≤ cutValue n ^ (r+1) := by
  obtain ⟨a,b⟩ := Nat.max_le.mp hn
  obtain ⟨l,u⟩ := Nat.max_le.mp b
  have h := two_losses a
  exact ILR.Joint.Trim.two_sided r l u h.1 h.2

set_option exponentiation.threshold 161000 in
theorem trim401 (hn : trimThreshold 400 ≤ n) :
    cutValue n ≤ worst n ^ 401 ∧ worst n ^ 400 ≤ cutValue n ^ 401 := by
  obtain ⟨l,u⟩ := trim_ratios 400 hn
  rw [Nat.mul_comm, Nat.pow_mul] at l
  exact ⟨Nat.le_of_not_lt (fun f => Nat.not_lt_of_le l (Nat.pow_lt_pow_left f (by decide))),u⟩

end ILR.FMII.System
