import ILR.Bounds.Structural
import ILRMathlib.Universal

namespace ILR.FMII.System
open ILR.Joint

theorem structural_lri (A : System n m) (hr : A.LocallyReachable) {t P : Nat}
    (ht : 0<t) (sc : SCCBound A.graph t) (md : Modulus A.graph P) :
    A.lri hr ≤ structural n t P :=
  A.surgery_lri_bound hr (structural_pos ht md.pos)
    (fun _ => structural_compress sc ht md _)

theorem structural_cone_iff (A : System n m) {t P : Nat}
    (ht : 0<t) (sc : SCCBound A.graph t) (md : Modulus A.graph P) :
    A.LocallyReachable ↔ A.coneFull (structural n t P) :=
  A.surgery_cone_iff (structural_pos ht md.pos)
    (fun _ => structural_compress sc ht md _)

theorem scc_lri (A : System n m) (hr : A.LocallyReachable) {t : Nat}
    (ht : 0<t) (sc : SCCBound A.graph t) :
    A.lri hr ≤ structural n t (period (t*t)) :=
  A.structural_lri hr ht sc (coarse sc)

theorem scc_cone_iff (A : System n m) {t : Nat} (ht : 0<t) (sc : SCCBound A.graph t) :
    A.LocallyReachable ↔ A.coneFull (structural n t (period (t*t))) :=
  A.structural_cone_iff ht sc (coarse sc)

theorem improved_lri (A : System n m) (hn : 0<n) (hr : A.LocallyReachable) :
    A.lri hr ≤ structural n n (period (n*n)) :=
  A.scc_lri hr hn (all_scc _)

theorem improved_cone_iff (A : System n m) (hn : 0<n) :
    A.LocallyReachable ↔ A.coneFull (structural n n (period (n*n))) :=
  A.scc_cone_iff hn (all_scc _)

end ILR.FMII.System
