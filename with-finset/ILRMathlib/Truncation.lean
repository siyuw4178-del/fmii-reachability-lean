import ILR.Bounds.Truncation
import ILRMathlib.Cut

namespace ILR.FMII.System
open ILR.Joint
open ILR.Joint.Free

/-- Real nonnegative FM-II; the graph certificate contains all channels at once. -/
theorem edge_cone_iff (A : System n m) {t P : Nat}
    (ht : 0<t) (sc : SCCBound A.graph t) (md : EdgeBudget A.graph t P) :
    A.LocallyReachable ↔ A.coneFull (Free.cap n t P) :=
  A.surgery_cone_iff (Free.cap_pos ht md.1) (fun _ => edge_compress sc ht md _)

theorem edge_lri (A : System n m) (hr : A.LocallyReachable) {t P : Nat}
    (ht : 0<t) (sc : SCCBound A.graph t) (md : EdgeBudget A.graph t P) :
    A.lri hr ≤ Free.cap n t P :=
  A.surgery_lri_bound hr (Free.cap_pos ht md.1) (fun _ => edge_compress sc ht md _)

theorem balanced_cone_iff (A : System n m) (hn : 0<n) {t : Nat}
    (ht : 0<t) (sc : SCCBound A.graph t) (k : Nat) :
    A.LocallyReachable ↔ A.coneFull (balancedLimit n t k) :=
  A.edge_cone_iff ht sc ((cut_spec n).1.edge_budget (landau_spec n).1 hn k sc)

theorem balanced_lri (A : System n m) (hn : 0<n) (hr : A.LocallyReachable) {t : Nat}
    (ht : 0<t) (sc : SCCBound A.graph t) (k : Nat) :
    A.lri hr ≤ balancedLimit n t k :=
  A.edge_lri hr ht sc ((cut_spec n).1.edge_budget (landau_spec n).1 hn k sc)

theorem trunc_cone_iff (A : System n m) (hn : 0<n) {t : Nat}
    (ht : 0<t) (sc : SCCBound A.graph t) (k j Y : Nat) :
    A.LocallyReachable ↔ A.coneFull (finiteLimit n t k j Y) :=
  A.edge_cone_iff ht sc ((trunc_cut hn Y).edge_budget (charge_edge hn j) hn k sc)

theorem trunc_lri (A : System n m) (hn : 0<n) (hr : A.LocallyReachable) {t : Nat}
    (ht : 0<t) (sc : SCCBound A.graph t) (k j Y : Nat) :
    A.lri hr ≤ finiteLimit n t k j Y :=
  A.edge_lri hr ht sc ((trunc_cut hn Y).edge_budget (charge_edge hn j) hn k sc)

theorem general_cone_iff (A : System n m) (hn : 0<n) (k j Y : Nat) :
    A.LocallyReachable ↔ A.coneFull (finiteLimit n n k j Y) :=
  A.trunc_cone_iff hn hn (all_scc _) k j Y

theorem general_lri (A : System n m) (hn : 0<n) (hr : A.LocallyReachable) (k j Y : Nat) :
    A.lri hr ≤ finiteLimit n n k j Y :=
  A.trunc_lri hn hr hn (all_scc _) k j Y

end ILR.FMII.System
