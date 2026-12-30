import ILR.Defs

namespace ILR

/-- Last-edge decomposition of a labelled directed walk. Vertices may repeat. -/
inductive Walk (G : Graph n) (U : Support n) : Nat → Nat → Fin n → Prop where
  | start {v} : U v = true → Walk G U 0 0 v
  | red {i j u v} : Walk G U i j u → G.red u v = true → Walk G U (i+1) j v
  | blue {i j u v} : Walk G U i j u → G.blue u v = true → Walk G U i (j+1) v

theorem post_iff (edge : Fin n → Fin n → Bool) (U : Support n) (v : Fin n) :
    post edge U v = true ↔ ∃ u : Fin n, U u = true ∧ edge u v = true := by
  simp [post, List.finRange]

theorem walk_sound (G : Graph n) (U : Support n) {i j v} :
    Walk G U i j v → reachSet G i j U v = true := by
  intro h
  induction h with
  | start h => simpa using h
  | @red i j u v hw he ih =>
    cases j with
    | zero =>
      rw [reach_red, post_iff]
      exact ⟨u, ih, he⟩
    | succ j =>
      rw [reach_mixed]
      simp only [union, Bool.or_eq_true]
      exact Or.inl ((post_iff G.red _ v).2 ⟨u, ih, he⟩)
  | @blue i j u v hw he ih =>
    cases i with
    | zero =>
      rw [reach_blue, post_iff]
      exact ⟨u, ih, he⟩
    | succ i =>
      rw [reach_mixed]
      simp only [union, Bool.or_eq_true]
      exact Or.inr ((post_iff G.blue _ v).2 ⟨u, ih, he⟩)

theorem walk_complete (G : Graph n) (U : Support n) (i j : Nat) (v : Fin n)
    (h : reachSet G i j U v = true) : Walk G U i j v := by
  match i, j with
  | 0, 0 => exact Walk.start (by simpa using h)
  | i+1, 0 =>
    rw [reach_red, post_iff] at h
    obtain ⟨u, hu, he⟩ := h
    exact Walk.red (walk_complete G U i 0 u hu) he
  | 0, j+1 =>
    rw [reach_blue, post_iff] at h
    obtain ⟨u, hu, he⟩ := h
    exact Walk.blue (walk_complete G U 0 j u hu) he
  | i+1, j+1 =>
    rw [reach_mixed] at h
    simp only [union, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨u, hu, he⟩ := (post_iff G.red _ v).1 h
      exact Walk.red (walk_complete G U i (j+1) u hu) he
    · obtain ⟨u, hu, he⟩ := (post_iff G.blue _ v).1 h
      exact Walk.blue (walk_complete G U (i+1) j u hu) he
termination_by i+j
decreasing_by all_goals omega

theorem reachSet_iff_walk (G : Graph n) (U : Support n) (i j : Nat) (v : Fin n) :
    reachSet G i j U v = true ↔ Walk G U i j v :=
  ⟨walk_complete G U i j v, walk_sound G U⟩

/-- The first edge is the coloured injection, using the same channel on both terms. -/
inductive InputWalk (G : Graph n) (U : InputSupport n) : Nat → Nat → Fin n → Prop where
  | red {i j v} : Walk G U.red i j v → InputWalk G U (i+1) j v
  | blue {i j v} : Walk G U.blue i j v → InputWalk G U i (j+1) v

theorem inputWalk_sound (G : Graph n) (U : InputSupport n) {i j v} :
    InputWalk G U i j v → inputSet G U i j v = true := by
  intro h
  cases h with
  | @red i j v h =>
    cases j with
    | zero => exact walk_sound G U.red h
    | succ j =>
      change (reachSet G i (j+1) U.red v || reachSet G (i+1) j U.blue v) = true
      exact Bool.or_eq_true_iff.mpr (Or.inl (walk_sound G U.red h))
  | @blue i j v h =>
    cases i with
    | zero => exact walk_sound G U.blue h
    | succ i =>
      change (reachSet G i (j+1) U.red v || reachSet G (i+1) j U.blue v) = true
      exact Bool.or_eq_true_iff.mpr (Or.inr (walk_sound G U.blue h))

theorem inputWalk_complete (G : Graph n) (U : InputSupport n) (i j : Nat) (v : Fin n) :
    inputSet G U i j v = true → InputWalk G U i j v := by
  intro h
  cases i with
  | zero =>
    cases j with
    | zero => simp [inputSet, empty] at h
    | succ j => exact InputWalk.blue (walk_complete G U.blue 0 j v h)
  | succ i =>
    cases j with
    | zero => exact InputWalk.red (walk_complete G U.red i 0 v h)
    | succ j =>
      change (reachSet G i (j+1) U.red v || reachSet G (i+1) j U.blue v) = true at h
      rcases Bool.or_eq_true_iff.mp h with h | h
      · exact InputWalk.red (walk_complete G U.red i (j+1) v h)
      · exact InputWalk.blue (walk_complete G U.blue (i+1) j v h)

theorem inputSet_iff_walk (G : Graph n) (U : InputSupport n) (i j : Nat) (v : Fin n) :
    inputSet G U i j v = true ↔ InputWalk G U i j v :=
  ⟨inputWalk_complete G U i j v, inputWalk_sound G U⟩

theorem IsPoint.hit {S : Support n} {s : Fin n} (h : IsPoint S s) : S s = true := by
  simpa [single] using h s

end ILR
