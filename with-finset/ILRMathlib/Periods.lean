import ILR.Bounds.Periods
import ILRMathlib.Patches
namespace ILR.FMII.System
open ILR.Joint

theorem skeleton_lri (A : System n m) (hr : A.LocallyReachable) {B : Nat}
    (hn : 0<n) (h : ∀ r, Skeleton A.graph (A.inputs r) B) :
    A.lri hr ≤ cap n (B+excess n) :=
  A.patch_lri hr hn (fun r => (h r).covered)

theorem skeleton_cone_iff (A : System n m) {B : Nat}
    (hn : 0<n) (h : ∀ r, Skeleton A.graph (A.inputs r) B) :
    A.LocallyReachable ↔ A.coneFull (cap n (B+excess n)) :=
  A.patch_cone_iff hn (fun r => (h r).covered)

end ILR.FMII.System
