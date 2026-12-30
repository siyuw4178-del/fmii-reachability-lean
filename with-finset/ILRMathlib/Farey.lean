import ILRMathlib.FastPinned
import ILR.Bounds.FareyPlan

namespace ILR.FMII.System
open ILR.Joint.Previsit.Reset
open ILR.Joint.Bridge (lcmList)
open ILR.Joint (period)
variable {F : Rig} {n : Nat}

/-- No change of dimension: the new right-phase addresses and
translated windows are realized in a nonnegative single-input system. -/
theorem farey_raw (fa : F.A.Nodup) (fb : F.B.Nodup) (hn : F.size=n) :
    ∃ (A : System n 1) (hr : A.LocallyReachable),
      A.PinOnly ∧ F.P ≤ A.lri hr * F.J := by
  subst n
  rw [←F.book_size]
  obtain ⟨red,_,⟨t,ht⟩,cost⟩ := Rig.graph_bounds fa fb
  let A := fromGraph F.net F.ports
  have hr : A.LocallyReachable :=
    ⟨t,ht.1,(fromGraph_cone_iff F.net F.ports ht.1).mpr ht⟩
  obtain ⟨hp,hc⟩ := A.lri_spec hr
  refine ⟨A,hr,⟨?_,fun v r => rfl⟩,cost _ ((fromGraph_cone_iff _ _ hp).mp hc)⟩
  intro v r
  change (if F.pin.red v then (1:ℝ) else 0) = _
  rw [red]
  simp [single,Rig.root,Fin.ext_iff]

theorem farey_pinned (G : Plan) :
    ∃ (A : System G.size 1) (hr : A.LocallyReachable),
      A.PinOnly ∧ lcmList G.ordinary ≤ A.lri hr * period G.Y := by
  obtain ⟨R,h,j,e,p,q⟩ := G.build
  rw [←p,←q]
  exact farey_raw h j e

theorem farey_cap (G : Plan) :
    lcmList G.ordinary ≤ pinWorst G.size * period G.Y := by
  obtain ⟨A,hr,p,h⟩ := farey_pinned G
  have ge : 0<G.size := by unfold Plan.size; have := G.length; omega
  exact Nat.le_trans h (Nat.mul_le_mul_right _ ((pin_spec ge).1 A hr p))

end ILR.FMII.System
