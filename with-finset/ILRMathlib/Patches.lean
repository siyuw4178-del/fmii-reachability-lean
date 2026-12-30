import ILR.Bounds.Patches
import ILRMathlib.Joint
namespace ILR.FMII.System
open ILR.Joint

theorem patch_lri (A : System n m) (hr : A.LocallyReachable) {B : Nat}
    (hn : 0<n) (h : ∀ r, Covered A.graph (A.inputs r) B) :
    A.lri hr ≤ cap n B :=
  A.joint_lri hr hn (period_pos _) (Nat.lt_succ_self _) (fun r => (h r).invariant hn)

theorem patch_cone_iff (A : System n m) {B : Nat}
    (hn : 0<n) (h : ∀ r, Covered A.graph (A.inputs r) B) :
    A.LocallyReachable ↔ A.coneFull (cap n B) :=
  A.joint_cone_iff hn (period_pos _) (Nat.lt_succ_self _) (fun r => (h r).invariant hn)

end ILR.FMII.System
