import ILRMathlib.RealMatrixBridge
import ILR.Bounds.Chain
import ILR.Sanity

namespace ILR.FMII

noncomputable def bitReal (b : Bool) : ℝ := if b then 1 else 0

private theorem bitReal_nonneg (b : Bool) : 0 ≤ bitReal b := by
  cases b <;> simp [bitReal]

private theorem bitReal_test (b : Bool) : decide (0 < bitReal b) = b := by
  cases b <;> simp [bitReal]

private theorem support_bitReal (S : Support n) : support (fun v => bitReal (S v)) = S :=
  funext (fun v => bitReal_test (S v))

/-- Realize every finite support pattern without making either injection color
a distinct physical input channel. -/
noncomputable def realize (G : Graph n) (U : Inputs n m) : System n m :=
  ⟨fun v u => bitReal (G.red u v), fun v u => bitReal (G.blue u v),
   fun v r => bitReal ((U r).red v), fun v r => bitReal ((U r).blue v),
   fun _ _ => bitReal_nonneg _, fun _ _ => bitReal_nonneg _,
   fun _ _ => bitReal_nonneg _, fun _ _ => bitReal_nonneg _⟩

@[simp] theorem graph_realize (G : Graph n) (U : Inputs n m) :
    (realize G U).graph = G := by
  cases G
  simp [realize, System.graph, bitReal_test]

@[simp] theorem inputs_realize (G : Graph n) (U : Inputs n m) :
    (realize G U).inputs = U := by
  funext r
  cases h : U r
  simp [realize, System.inputs, h, support_bitReal]

theorem realize_cone (G : Graph n) (U : Inputs n m) (N : Nat) (hN : 0 < N) :
    (realize G U).coneFull N ↔ IsReachableIn G U N := by
  simpa only [graph_realize, inputs_realize] using (realize G U).cone_iff N hN

theorem matrix_chain_sharp (hn : 0 < n) (N : Nat) (hN : 0 < N) :
    (realize (Chain.graph n) (Chain.inputs n)).coneFull N ↔ n ≤ N :=
  (realize_cone _ _ N hN).trans (Chain.sharp hn N)

theorem matrix_chain_lri (hn : 0 < n)
    (h : (realize (Chain.graph n) (Chain.inputs n)).LocallyReachable) :
    (realize (Chain.graph n) (Chain.inputs n)).lri h = n := by
  let A := realize (Chain.graph n) (Chain.inputs n)
  have hp := A.lri_spec h
  exact Nat.le_antisymm (A.lri_min h n hn ((matrix_chain_sharp hn n hn).mpr (le_refl n)))
    ((matrix_chain_sharp hn (A.lri h) hp.1).mp hp.2)

example : (realize Sanity.mixed Sanity.mixedInput).coneFull 3 :=
  (realize_cone _ _ 3 (by decide)).mpr (by decide)

example : ¬ (realize Sanity.mixed Sanity.mixedInput).coneFull 2 :=
  fun h => (by decide : ¬ IsReachableIn Sanity.mixed Sanity.mixedInput 2)
    ((realize_cone _ _ 2 (by decide)).mp h)

example (A : System 0 m) (N : Nat) : A.coneFull N := by
  intro x _
  exact ⟨fun _ => 0, fun _ => le_rfl, fun v => Fin.elim0 v⟩

example (A : System n 0) (hn : 0 < n) (N : Nat) (hN : 0 < N) :
    ¬ A.coneFull N := by
  intro h
  obtain ⟨r, _⟩ := ((A.cone_iff N hN).mp h).2 ⟨0, hn⟩
  exact Fin.elim0 r

/-- Original four-state mixed-column example from stage one. -/
def example4Graph : Graph 4 :=
  ⟨fun u v => decide ((u = 1 ∨ u = 2) ∧ v = 3),
   fun u v => decide ((u = 0 ∨ u = 3) ∧ v = 2)⟩

def example4Inputs : Inputs 4 1 := fun _ => ⟨single 0, single 1⟩

example : (realize example4Graph example4Inputs).coneFull 3 :=
  (realize_cone _ _ 3 (by decide)).mpr (by decide)

example : ¬ (realize example4Graph example4Inputs).coneFull 2 :=
  fun h => (by decide : ¬ IsReachableIn example4Graph example4Inputs 2)
    ((realize_cone _ _ 2 (by decide)).mp h)

example (v : Fin 4) :
    support ((realize example4Graph example4Inputs).column 0 1 1) v =
      decide (v = 2 ∨ v = 3) := by
  rw [System.column_support, graph_realize, inputs_realize]
  have h : ∀ w : Fin 4, inputSet example4Graph (example4Inputs 0) 1 1 w =
      decide (w = 2 ∨ w = 3) := by decide
  exact h v

end ILR.FMII

