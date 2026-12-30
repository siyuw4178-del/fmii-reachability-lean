import ILR.Bounds.Exponential
import ILRMathlib.Truncation

namespace ILR.FMII.System
open ILR.Joint.Free

theorem exponential_lri (A : System n m) (hn : 0<n) (hr : A.LocallyReachable) :
    A.lri hr ≤ 2^(18 * ((root (Nat.log2 n) + 1) * n)) :=
  Nat.le_trans (A.general_lri hn hr _ _ _) (finite_pow hn)

theorem exponential_cone_iff (A : System n m) (hn : 0<n) :
    A.LocallyReachable ↔ A.coneFull (2^(18 * ((root (Nat.log2 n) + 1) * n))) := by
  have pos : 0<exponential n := Nat.pow_pos (by decide)
  change A.LocallyReachable ↔ A.coneFull (exponential n)
  constructor
  · intro h
    exact (A.cone_iff _ pos).mpr ((exponential_iff hn _ _).mp (A.graph_local h))
  exact fun h => ⟨_,pos,h⟩

end ILR.FMII.System
