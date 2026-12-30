import ILRMathlib.Commuting
import ILR.Bounds.Surgery

namespace ILR.FMII.System

/-- The bound here is conditional on the cut/lift interface.
    No decomposition into simple cycle components is assumed or proved. -/
theorem surgery_cone_iff (A : System n m) {C : Nat} (hp : 0 < C)
    (hc : ∀ r, Surgery.Compressible A.graph (A.inputs r) C) :
    A.LocallyReachable ↔ A.coneFull C := by
  constructor
  · intro h
    exact (A.cone_iff _ hp).mpr (Surgery.bound hp hc (A.graph_local h))
  · exact fun h => ⟨C, hp, h⟩

theorem surgery_lri_bound (A : System n m) (hr : A.LocallyReachable)
    {C : Nat} (hp : 0 < C) (hc : ∀ r, Surgery.Compressible A.graph (A.inputs r) C) :
    A.lri hr ≤ C :=
  A.lri_min hr C hp ((A.surgery_cone_iff hp hc).mp hr)

theorem uniform_lri_bound (A : System n m) (hr : A.LocallyReachable)
    {a h p q : Nat} (hh : 0 < h) (hp : 0 < p+q)
    (hc : ∀ r, Surgery.Uniform A.graph (A.inputs r) a h p q) :
    A.lri hr ≤ a+h*(p+q) :=
  A.surgery_lri_bound hr (Nat.add_pos_right a (Nat.mul_pos hh hp))
    (fun r => (hc r).compressible)

end ILR.FMII.System
