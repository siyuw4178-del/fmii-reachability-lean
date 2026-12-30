import ILRMathlib.Surgery
import ILR.Bounds.Joint

namespace ILR.FMII.System
open ILR.Joint

theorem joint_lri (A : System n m) (hr : A.LocallyReachable) {D P C : Nat}
    (hn : 0<n) (hp : 0<P) (hC : D+2*n<C)
    (h : ∀ r, Invariant A.graph (A.inputs r) D P) :
    A.lri hr ≤ horizon n C P :=
  A.surgery_lri_bound hr (horizon_pos hp) (fun r => (h r).compressible hn hp hC)

theorem joint_cone_iff (A : System n m) {D P C : Nat}
    (hn : 0<n) (hp : 0<P) (hC : D+2*n<C)
    (h : ∀ r, Invariant A.graph (A.inputs r) D P) :
    A.LocallyReachable ↔ A.coneFull (horizon n C P) :=
  A.surgery_cone_iff (horizon_pos hp) (fun r => (h r).compressible hn hp hC)

end ILR.FMII.System
