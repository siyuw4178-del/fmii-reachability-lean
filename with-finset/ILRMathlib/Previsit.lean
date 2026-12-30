import ILRMathlib.Pinned
import ILR.Bounds.PrevisitGraph

namespace ILR.FMII.System
open ILR.Joint.Previsit
variable {F : Rig} {n : Nat}

/-- The explicit pre-visit construction, without any state blowup. -/
theorem previsit_raw (fa : F.A.Nodup) (fb : F.B.Nodup) (hn : F.size=n) :
    ∃ (A : System n 1) (hr : A.LocallyReachable),
      (∀ v r, A.B₁ v r = if v.val=0 then 1 else 0) ∧ (∀ v r, A.B₂ v r = 0) ∧
      F.L+2+F.M*Nat.lcm F.P F.Q ≤ A.lri hr := by
  subst n
  rw [←F.book_size]
  obtain ⟨red,_,⟨t,ht⟩,cost⟩ := Rig.graph_bounds fa fb
  let A := fromGraph F.net F.ports
  have hr : A.LocallyReachable :=
    ⟨t,ht.1,(fromGraph_cone_iff F.net F.ports ht.1).mpr ht⟩
  obtain ⟨hp,hc⟩ := A.lri_spec hr
  refine ⟨A,hr,?_,fun v r => rfl,cost _ ((fromGraph_cone_iff _ _ hp).mp hc)⟩
  intro v r
  change (if F.pin.red v then (1:ℝ) else 0) = _
  rw [red]
  simp [single,Rig.root,Fin.ext_iff]

theorem previsit_pinned (fa : F.A.Nodup) (fb : F.B.Nodup) (hn : F.size=n+1) :
    ∃ (A : System (n+1) 1) (hr : A.LocallyReachable),
      A.Pinned ∧ F.L+2+F.M*Nat.lcm F.P F.Q ≤ A.lri hr := by
  obtain ⟨A,hr,e,f,g⟩ := previsit_raw fa fb hn
  refine ⟨A,hr,⟨?_,f⟩,g⟩
  intro v r
  rw [e]
  by_cases h : v=0
  · subst v;rfl
  rw [if_neg h,if_neg (show v.val≠0 from fun u => h (Fin.ext u))]

end ILR.FMII.System
