import ILRMathlib.Hinge
import ILR.Bounds.ChargeGraph
namespace ILR.FMII.System
open ILR.Joint
open ILR.Joint.Free
open ILR.Joint.Direct (bits)
variable {n m : Nat}

/-- All nonnegative real FM-II systems; any finite input count. -/
theorem charge_lri (A : System n m) (h : A.LocallyReachable) (hn : 0<n) :
    A.lri h ≤ cutValue n * 2^(bits n*Charge.scale) :=
  Nat.le_trans (A.surgery_lri_bound h (Free.cap_pos hn (Charge.ceiling_pos hn))
    (fun _ => Charge.compress hn A.graph _)) (Charge.cap_cost hn)

theorem charge_upper (hn : 0<n) :
    worst n ≤ cutValue n * 2^(bits n*Charge.scale) :=
  (worst_spec hn).2 _ fun _ A h => A.charge_lri h hn

/-- The single-sided loss is at most polynomial on every positive budget. -/
theorem charge_polynomial (hn : 0<n) :
    worst n ≤ cutValue n * (2*n)^3200000 :=
  Nat.le_trans (charge_upper hn) (Nat.mul_le_mul_left _ (Charge.polynomial hn))

theorem charge_bits (hn : 0<n) :
    (worst n).log2-(cutValue n).log2≤3200000*(n.log2+1) := by
  by_cases e : 0<worst n
  · have g := length_le e (charge_upper hn)
    unfold bits Charge.scale at g
    omega
  have z : worst n=0 := by omega
  rw [z];simp

end ILR.FMII.System
