import ILRMathlib.RealMatrixBridge
import ILR.Bounds.CommutingSharp

/-!
Sharp LRI bounds for FM-II nonnegative real matrices whose two *support*
relations are commuting partial maps.  Commutation of the numerical matrices
is not assumed.  Conversely, any finite coloured support system is realized
by a zero–one nonnegative real system, preserving every positive horizon.
-/
namespace ILR.FMII
namespace System

theorem graph_local (A : System n m) (h : A.LocallyReachable) :
    ILR.LocallyReachable A.graph A.inputs := by
  obtain ⟨N, hN, full⟩ := h
  exact ⟨N, (A.cone_iff N hN).mp full⟩

theorem commuting_cone_iff (A : System n m) (hc : CommutingPartial A.graph) :
    A.LocallyReachable ↔ A.coneFull (n+1) := by
  constructor
  · intro h
    exact (A.cone_iff _ (by omega)).mpr (commuting_bound hc (A.graph_local h))
  · exact fun h => ⟨n+1, by omega, h⟩

theorem commuting_lri_bound (A : System n m) (h : A.LocallyReachable)
    (hc : CommutingPartial A.graph) : A.lri h ≤ n+1 :=
  A.lri_min h _ (by omega) ((A.commuting_cone_iff hc).mp h)

theorem commuting_one_colour_cone_iff (A : System n m) (hn : 0 < n)
    (hc : CommutingPartial A.graph)
    (one : ∀ r, (A.inputs r).blue = empty ∨ (A.inputs r).red = empty) :
    A.LocallyReachable ↔ A.coneFull n := by
  constructor
  · intro h
    exact (A.cone_iff n hn).mpr (commuting_one_colour_bound hn hc one (A.graph_local h))
  · exact fun h => ⟨n, hn, h⟩

theorem commuting_one_colour_lri_bound (A : System n m) (h : A.LocallyReachable)
    (hn : 0 < n) (hc : CommutingPartial A.graph)
    (one : ∀ r, (A.inputs r).blue = empty ∨ (A.inputs r).red = empty) :
    A.lri h ≤ n :=
  A.lri_min h _ hn ((A.commuting_one_colour_cone_iff hn hc one).mp h)

theorem one_state_lri (A : System 1 m) (h : A.LocallyReachable) : A.lri h = 1 := by
  have hi := A.lri_min h 1 (by decide)
    ((A.cone_iff 1 (by decide)).mpr (one_state_bound (A.graph_local h)))
  have lo := (A.lri_spec h).1
  omega

private noncomputable def bit (b : Bool) : ℝ := if b then 1 else 0

private theorem bit_nonneg (b : Bool) : 0 ≤ bit b := by
  cases b <;> simp [bit]

private theorem bit_support (b : Bool) : decide (0 < bit b) = b := by
  cases b <;> simp [bit]

/-- Realize the support pattern, reversing the edge arguments to obtain matrix rows. -/
noncomputable def fromGraph (G : Graph n) (U : Inputs n m) : System n m where
  A₁ v u := bit (G.red u v)
  A₂ v u := bit (G.blue u v)
  B₁ v r := bit ((U r).red v)
  B₂ v r := bit ((U r).blue v)
  A₁_nonneg _ _ := bit_nonneg _
  A₂_nonneg _ _ := bit_nonneg _
  B₁_nonneg _ _ := bit_nonneg _
  B₂_nonneg _ _ := bit_nonneg _

@[simp] theorem fromGraph_graph (G : Graph n) (U : Inputs n m) :
    (fromGraph G U).graph = G := by
  have r : (fun u v => decide (0 < bit (G.red u v))) = G.red :=
    funext fun _ => funext fun _ => bit_support _
  have b : (fun u v => decide (0 < bit (G.blue u v))) = G.blue :=
    funext fun _ => funext fun _ => bit_support _
  simp only [graph, fromGraph, r, b]

@[simp] theorem fromGraph_inputs (G : Graph n) (U : Inputs n m) :
    (fromGraph G U).inputs = U := by
  funext r
  have a : (fun v => decide (0 < bit ((U r).red v))) = (U r).red :=
    funext fun _ => bit_support _
  have b : (fun v => decide (0 < bit ((U r).blue v))) = (U r).blue :=
    funext fun _ => bit_support _
  change InputSupport.mk (fun v => decide (0 < bit ((U r).red v)))
      (fun v => decide (0 < bit ((U r).blue v))) = U r
  rw [a,b]

theorem fromGraph_cone_iff (G : Graph n) (U : Inputs n m) {N : Nat} (hp : 0 < N) :
    (fromGraph G U).coneFull N ↔ IsReachableIn G U N := by
  rw [cone_iff _ N hp, fromGraph_graph, fromGraph_inputs]

theorem fromGraph_exact (G : Graph n) (U : Inputs n m) (t : Nat) (ht : 0 < t)
    (profile : ∀ N, IsReachableIn G U N ↔ t ≤ N) :
    ∃ h : (fromGraph G U).LocallyReachable, (fromGraph G U).lri h = t := by
  have yes := (fromGraph_cone_iff G U ht).mpr ((profile t).mpr (Nat.le_refl _))
  have h : (fromGraph G U).LocallyReachable := ⟨t, ht, yes⟩
  refine ⟨h, Nat.le_antisymm ((fromGraph G U).lri_min h t ht yes) ?_⟩
  obtain ⟨hp, hc⟩ := (fromGraph G U).lri_spec h
  exact (profile _).mp ((fromGraph_cone_iff G U hp).mp hc)

/-- One channel already attains n+1 in each dimension n≥2. -/
theorem commuting_lri_sharp (hn : 2 ≤ n) :
    ∃ A : System n 1, CommutingPartial A.graph ∧
      ∃ h : A.LocallyReachable, A.lri h = n+1 := by
  refine ⟨fromGraph (CommutingSharp.graph n) (CommutingSharp.inputs n), ?_, ?_⟩
  · rw [fromGraph_graph]
    exact CommutingSharp.commuting n
  · exact fromGraph_exact _ _ _ (by omega) (CommutingSharp.sharp hn)

/-- A single red-only channel already attains n in each positive dimension. -/
theorem commuting_one_colour_lri_sharp (hn : 0 < n) :
    ∃ A : System n 1, CommutingPartial A.graph ∧
      (∀ r, (A.inputs r).blue = empty) ∧
      ∃ h : A.LocallyReachable, A.lri h = n := by
  refine ⟨fromGraph (Chain.graph n) (Chain.inputs n), ?_, ?_, ?_⟩
  · rw [fromGraph_graph]
    exact Chain.commuting n
  · rw [fromGraph_inputs]
    exact fun _ => rfl
  · exact fromGraph_exact _ _ _ hn (Chain.sharp hn)

end System
end ILR.FMII
