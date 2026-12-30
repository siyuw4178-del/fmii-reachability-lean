import ILRMathlib.Fusion
import ILR.Bounds.HingeGraph
namespace ILR.FMII.System
open ILR.Joint
open ILR.Joint.Free
variable {n m : Nat}

theorem hinge_lri (A : System n m) (h : A.LocallyReachable) (hn : 1152≤n.log2) :
    A.lri h ≤ cutValue n * 2^(Hinge.upperBits n) := by
  have pos : 0<n := by have := Nat.log2_le_self n;omega
  exact Nat.le_trans (A.edge_lri h pos (all_scc A.graph) ((Hinge.chooseFine hn).budget _))
    (Hinge.chooseFine hn).cost

/-- One-sided improvement; no such exponent is asserted for the reverse direction. -/
theorem hinge_upper (hn : 1152≤n.log2) :
    worst n ≤ cutValue n * 2^(Hinge.upperBits n) := by
  have pos : 0<n := by have := Nat.log2_le_self n;omega
  exact (worst_spec pos).2 _ fun _ A h => A.hinge_lri h hn

theorem hinge_bits (hn : 1152≤n.log2) :
    (worst n).log2-(cutValue n).log2≤Hinge.upperBits n := by
  have v : 2≤n := by have := Nat.log2_le_self n;omega
  obtain ⟨p,u,t⟩ := pin_range v
  have g := length_le (by omega : 0<worst n) (hinge_upper hn)
  omega

theorem hinge_sixth (hn : 1152≤n.log2) :
    ((worst n).log2-(cutValue n).log2)^6 ≤ (2^47)^6*n^2*(n.log2+1)^9 :=
  Nat.le_trans (Nat.pow_le_pow_left (hinge_bits hn) 6)
    (Hinge.exponent n (Hinge.chooseFine hn).pos)

end ILR.FMII.System
