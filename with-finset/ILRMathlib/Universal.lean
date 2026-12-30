import ILR.Bounds.Universal
import ILRMathlib.Periods

/-! Fully general, effective but non-sharp horizon.
    No graph restriction, certificate, or assumed period decomposition. -/
namespace ILR.FMII.System
open ILR.Joint

theorem universal_lri (A : System n m) (hn : 0<n) (hr : A.LocallyReachable) :
    A.lri hr ≤ universal n :=
  A.skeleton_lri hr hn (fun r => all_skeleton _ (A.inputs r))

theorem universal_cone_iff (A : System n m) (hn : 0<n) :
    A.LocallyReachable ↔ A.coneFull (universal n) :=
  A.skeleton_cone_iff hn (fun r => all_skeleton _ (A.inputs r))

end ILR.FMII.System
