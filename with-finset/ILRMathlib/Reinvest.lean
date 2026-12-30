import ILRMathlib.FareyDyad
import ILR.Bounds.ReinvestGraph
namespace ILR.FMII.System
open ILR.Joint
open ILR.Joint.Free
variable {n m : Nat}

theorem reinvest_lri (A : System n m) (h : A.LocallyReachable) (hn : 4608≤n.log2) :
    A.lri h ≤ cutValue n * 2^(13*root (n*(n.log2+1))) := by
  have pos : 0<n := by have := Nat.log2_le_self n;omega
  exact Nat.le_trans (A.edge_lri h pos (all_scc A.graph) (Reinvest.edgeBudget hn (all_scc _)))
    (Reinvest.cap_le pos)

/-- One-sided improvement; there is no square-root claim for the reverse direction. -/
theorem reinvest_upper (hn : 4608≤n.log2) :
    worst n ≤ cutValue n * 2^(13*root (n*(n.log2+1))) := by
  have pos : 0<n := by have := Nat.log2_le_self n;omega
  exact (worst_spec pos).2 _ fun _ A h => A.reinvest_lri h hn

theorem reinvest_bits (hn : 4608≤n.log2) :
    (worst n).log2-(cutValue n).log2≤13*root (n*(n.log2+1)) := by
  have v : 2≤n := by have := Nat.log2_le_self n;omega
  obtain ⟨p,u,t⟩ := pin_range v
  have g := length_le (by omega : 0<worst n) (reinvest_upper hn)
  omega

end ILR.FMII.System
