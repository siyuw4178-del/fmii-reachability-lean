import ILR.Bounds.Cut
import ILRMathlib.Structural

namespace ILR.FMII.System
open ILR.Joint

theorem cut_lri (A : System n m) (hr : A.LocallyReachable) {t P : Nat}
    (ht : 0<t) (sc : SCCBound A.graph t) (md : CutBudget A.graph t P) :
    A.lri hr ≤ structural n t P :=
  A.surgery_lri_bound hr (structural_pos ht md.pos)
    (fun _ => cut_compress sc ht md _)

theorem cut_cone_iff (A : System n m) {t P : Nat}
    (ht : 0<t) (sc : SCCBound A.graph t) (md : CutBudget A.graph t P) :
    A.LocallyReachable ↔ A.coneFull (structural n t P) :=
  A.surgery_cone_iff (structural_pos ht md.pos)
    (fun _ => cut_compress sc ht md _)

end ILR.FMII.System
