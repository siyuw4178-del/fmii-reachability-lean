import ILRMathlib.Reinvest
import ILR.Bounds.FusionGraph
namespace ILR.FMII.System
open ILR.Joint
open ILR.Joint.Free
variable {n m : Nat}

theorem fusion_lri (A : System n m) (h : A.LocallyReachable) (hn : 1152≤n.log2) :
    A.lri h ≤ cutValue n * 2^(Fusion.bitsLoss n) := by
  have pos : 0<n := by have := Nat.log2_le_self n;omega
  exact Nat.le_trans (A.edge_lri h pos (all_scc A.graph) ((Fusion.fixBand hn).budget _))
    (Fusion.fixBand hn).cost

/-- One-sided improvement; no such exponent is asserted for the reverse direction. -/
theorem fusion_upper (hn : 1152≤n.log2) :
    worst n ≤ cutValue n * 2^(Fusion.bitsLoss n) := by
  have pos : 0<n := by have := Nat.log2_le_self n;omega
  exact (worst_spec pos).2 _ fun _ A h => A.fusion_lri h hn

theorem fusion_bits (hn : 1152≤n.log2) :
    (worst n).log2-(cutValue n).log2≤Fusion.bitsLoss n := by
  have v : 2≤n := by have := Nat.log2_le_self n;omega
  obtain ⟨p,u,t⟩ := pin_range v
  have g := length_le (by omega : 0<worst n) (fusion_upper hn)
  omega

theorem fusion_ninth (hn : 1152≤n.log2) :
    ((worst n).log2-(cutValue n).log2)^9 ≤ (2^54)^9*n^4*(n.log2+1)^18 :=
  Nat.le_trans (Nat.pow_le_pow_left (fusion_bits hn) 9)
    (Fusion.exponent n (Fusion.fixBand hn).pos)

end ILR.FMII.System
