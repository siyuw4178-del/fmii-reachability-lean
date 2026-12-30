import ILR.GraphLemmas
import ILR.Bounds.ShortWord

/-!
FM-II with commuting partial maps.  'none' is a genuine absorbing state;
commutation requires equality even when one composite is undefined.
The support of an input channel may be arbitrary in BOTH colours.
-/

namespace ILR

namespace CommutingAction

variable {n : Nat} {F : CommutingAction (Fin n)} {G : Graph n}

structure Realizes (F : CommutingAction (Fin n)) (G : Graph n) : Prop where
  red : ∀ u v, G.red u v = true ↔ F.step true (some u) = some v
  blue : ∀ u v, G.blue u v = true ↔ F.step false (some u) = some v

def word (i j : Nat) := List.replicate i true ++ List.replicate j false

theorem end_red (F : CommutingAction (Fin n)) (i j : Nat) (x : Option (Fin n)) :
    F.run (word (i+1) j) x = F.step true (F.run (word i j) x) := by
  simp only [word, List.replicate_succ, List.cons_append, run_cons, run_step]

theorem end_blue (F : CommutingAction (Fin n)) (i j : Nat) (x : Option (Fin n)) :
    F.run (word i (j+1)) x = F.step false (F.run (word i j) x) := by
  unfold word
  rw [List.replicate_succ', ← List.append_assoc, run_append, run_cons, run_nil]

theorem count_length (w : List Bool) : w.count true + w.count false = w.length := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a <;> simp [List.count_cons] <;> omega

theorem normalize (F : CommutingAction (Fin n)) (w : List Bool) (x : Option (Fin n)) :
    F.run (word (w.count true) (w.count false)) x = F.run w x := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a <;> simp [List.count_cons, end_red, end_blue, ih, run_step]

private theorem post_of_run {R U : Support n} {w : List Bool}
    (base : ∀ v, R v = true ↔ ∃ u, U u = true ∧ F.run w (some u) = some v)
    {a : Bool} {edge : Fin n → Fin n → Bool}
    (real : ∀ u v, edge u v = true ↔ F.step a (some u) = some v) (v : Fin n) :
    post edge R v = true ↔ ∃ u, U u = true ∧ F.step a (F.run w (some u)) = some v := by
  rw [post_iff]
  constructor
  · rintro ⟨z, hz, hav⟩
    obtain ⟨u, hu, eq⟩ := (base z).mp hz
    exact ⟨u, hu, by rw [eq]; exact (real z v).mp hav⟩
  · rintro ⟨u, hu, eq⟩
    cases h : F.run w (some u) with
    | none => rw [h, dead] at eq; contradiction
    | some z =>
      rw [h] at eq
      exact ⟨z, (base z).mpr ⟨u, hu, h⟩, (real z v).mpr eq⟩

/-- All interleavings have the same partial action. -/
theorem reach_iff (h : F.Realizes G) (U : Support n) (i j : Nat) (v : Fin n) :
    reachSet G i j U v = true ↔ ∃ u, U u = true ∧ F.run (word i j) (some u) = some v := by
  induction i generalizing j v with
  | zero =>
    induction j generalizing v with
    | zero => simp [word]
    | succ j ih =>
      rw [reach_blue, post_of_run ih h.blue]
      simp only [end_blue]
  | succ i ih =>
    induction j generalizing v with
    | zero =>
      rw [reach_red, post_of_run (ih 0) h.red]
      simp only [end_red]
    | succ j jh =>
      rw [reach_mixed]
      simp only [union, Bool.or_eq_true, post_of_run (ih (j+1)) h.red, post_of_run jh h.blue]
      simp only [← end_red, ← end_blue, or_self]

private theorem reach_after_post (h : F.Realizes G) (U : Support n)
    {a : Bool} {edge : Fin n → Fin n → Bool}
    (real : ∀ u v, edge u v = true ↔ F.step a (some u) = some v)
    (i j : Nat) (v : Fin n) :
    reachSet G i j (post edge U) v = true ↔
       ∃ u, U u = true ∧ F.step a (F.run (word i j) (some u)) = some v := by
  rw [reach_iff h]
  constructor
  · rintro ⟨z, hz, eq⟩
    obtain ⟨u, hu, e⟩ := (post_iff edge U z).mp hz
    exact ⟨u, hu, by rw [← run_step, (real u z).mp e]; exact eq⟩
  · rintro ⟨u, hu, eq⟩
    rw [← run_step] at eq
    cases he : F.step a (some u) with
    | none => rw [he, run_dead] at eq; contradiction
    | some z =>
      rw [he] at eq
      exact ⟨z, (post_iff edge U z).mpr ⟨u, hu, (real u z).mpr he⟩, eq⟩

theorem reach_union (h : F.Realizes G) (S T : Support n) (i j : Nat) :
    reachSet G i j (union S T) = union (reachSet G i j S) (reachSet G i j T) := by
  funext v
  apply Bool.eq_iff_iff.mpr
  simp only [union, Bool.or_eq_true, reach_iff h]
  constructor
  · rintro ⟨u, hu | hu, e⟩
    · exact .inl ⟨u, hu, e⟩
    · exact .inr ⟨u, hu, e⟩
  · rintro (⟨u, hu, e⟩ | ⟨u, hu, e⟩)
    · exact ⟨u, .inl hu, e⟩
    · exact ⟨u, .inr hu, e⟩

/-- The mixed seed includes both colour orders; these are not two inputs. -/
def mixedSeed (G : Graph n) (U : InputSupport n) :=
  union (post G.blue U.red) (post G.red U.blue)

theorem input_mixed (h : F.Realizes G) (U : InputSupport n) (i j : Nat) :
    inputSet G U (i+1) (j+1) = reachSet G i j (mixedSeed G U) := by
  rw [inputSet, mixedSeed, reach_union h]
  have a : reachSet G i (j+1) U.red = reachSet G i j (post G.blue U.red) := by
    funext v
    apply Bool.eq_iff_iff.mpr
    rw [reach_iff h, reach_after_post h U.red h.blue]
    simp only [end_blue]
  have b : reachSet G (i+1) j U.blue = reachSet G i j (post G.red U.blue) := by
    funext v
    apply Bool.eq_iff_iff.mpr
    rw [reach_iff h, reach_after_post h U.blue h.red]
    simp only [end_red]
  rw [a, b]

/-- A singleton state response always has a witness of length at most n-1,
    with neither colour count increased. -/
theorem shorten_point (h : F.Realizes G) {U : Support n} {s : Fin n} {i j : Nat}
    (p : IsPoint (reachSet G i j U) s) :
    ∃ i' j' : Nat, i' ≤ i ∧ j' ≤ j ∧ i' + j' < n ∧ IsPoint (reachSet G i' j' U) s := by
  obtain ⟨x, _, ex⟩ := (reach_iff h U i j s).mp p.hit
  let D : List (Option (Fin n)) := none :: (List.finRange n).map some
  have all : ∀ z, z ∈ D := by
    intro z
    cases z <;> simp [D, List.finRange]
  have live : F.run (word i j) (some x) ≠ none := by rw [ex]; simp
  obtain ⟨v, len, cnt, ev⟩ :=
    F.shorten D (all _) (fun _ _ _ => all _) (word i j) _ (all (some x)) live
  refine ⟨v.count true, v.count false, ?_, ?_, ?_, ?_⟩
  · simpa [word, List.count_replicate] using cnt true
  · simpa [word, List.count_replicate] using cnt false
  · rw [count_length]
    simp only [D, List.length_cons, List.length_map, List.length_finRange] at len
    omega
  · have agree (z : Fin n) (hz : U z = true) :
        F.run v (some z) = F.run (word i j) (some z) := by
      apply ev _ (all _)
      cases eq : F.run (word i j) (some z) with
      | none => exact Or.inl rfl
      | some t =>
        have ht := (reach_iff h U i j t).mpr ⟨z, hz, eq⟩
        rw [p t] at ht
        have ts : t = s := by simpa [single] using ht
        exact Or.inr (by rw [ts, ex])
    intro t
    rw [← p t]
    apply Bool.eq_iff_iff.mpr
    rw [reach_iff h, reach_iff h]
    constructor
    · rintro ⟨z, hz, eq⟩
      rw [normalize, agree z hz] at eq
      exact ⟨z, hz, eq⟩
    · rintro ⟨z, hz, eq⟩
      exact ⟨z, hz, by rw [normalize, agree z hz, eq]⟩

theorem shorten_input (h : F.Realizes G) {U : InputSupport n} {s : Fin n} {i j : Nat}
    (p : IsPoint (inputSet G U i j) s) :
    ∃ a b : Nat, a ≤ i ∧ b ≤ j ∧ 0 < a+b ∧ a+b ≤ n+1 ∧ IsPoint (inputSet G U a b) s := by
  cases i with
  | zero =>
    cases j with
    | zero => have e := p.hit; simp [inputSet, empty] at e
    | succ j =>
      rw [inputSet] at p
      obtain ⟨a, b, ha, hb, len, e⟩ := shorten_point h p
      have z := Nat.eq_zero_of_le_zero ha
      subst a
      exact ⟨0, b+1, by omega, by omega, by omega, by omega, e⟩
  | succ i =>
    cases j with
    | zero =>
      rw [inputSet] at p
      obtain ⟨a, b, ha, hb, len, e⟩ := shorten_point h p
      have z := Nat.eq_zero_of_le_zero hb
      subst b
      exact ⟨a+1, 0, by omega, by omega, by omega, by omega, e⟩
    | succ j =>
      rw [input_mixed h] at p
      obtain ⟨a, b, ha, hb, len, e⟩ := shorten_point h p
      exact ⟨a+1, b+1, by omega, by omega, by omega, by omega, by rw [input_mixed h]; exact e⟩

end CommutingAction

def CommutingPartial (G : Graph n) : Prop :=
  ∃ F : CommutingAction (Fin n), F.Realizes G

/-- Two input colours are allowed on each channel. The LRI is at most n+1. -/
theorem commuting_bound {G : Graph n} {U : Inputs n m}
    (hc : CommutingPartial G) (hr : LocallyReachable G U) :
    IsReachableIn G U (n+1) := by
  obtain ⟨_, h⟩ := hc
  obtain ⟨_, _, hr⟩ := hr
  refine ⟨by omega, ?_⟩
  intro s
  obtain ⟨r, _, _, _, _, p⟩ := hr s
  obtain ⟨a, b, _, _, pos, le, q⟩ := CommutingAction.shorten_input h p
  exact ⟨r, ⟨a, by omega⟩, ⟨b, by omega⟩, pos, le, q⟩


namespace CommutingAction
variable {n : Nat} {F : CommutingAction (Fin n)} {G : Graph n}

private theorem reach_empty (h : F.Realizes G) (i j : Nat) :
    reachSet G i j empty = empty := by
  funext v
  apply Bool.eq_iff_iff.mpr
  rw [reach_iff h]
  simp [empty]

private theorem red_only (h : F.Realizes G) (U : InputSupport n) (e : U.blue = empty)
    (i j : Nat) : inputSet G U (i+1) j = reachSet G i j U.red := by
  cases j with
  | zero => rfl
  | succ j =>
    rw [inputSet, e, reach_empty h]
    funext v
    simp [union, empty]

private theorem blue_only (h : F.Realizes G) (U : InputSupport n) (e : U.red = empty)
    (i j : Nat) : inputSet G U i (j+1) = reachSet G i j U.blue := by
  cases i with
  | zero => rfl
  | succ i =>
    rw [inputSet, e, reach_empty h]
    funext v
    simp [union, empty]

theorem shorten_one_colour (h : F.Realizes G) {U : InputSupport n}
    (one : U.blue = empty ∨ U.red = empty) {s : Fin n} {i j : Nat}
    (p : IsPoint (inputSet G U i j) s) :
    ∃ a b : Nat, 0 < a+b ∧ a+b ≤ n ∧ IsPoint (inputSet G U a b) s := by
  rcases one with e | e
  · cases i with
    | zero =>
      have hit := p.hit
      cases j with
      | zero => simp [inputSet, empty] at hit
      | succ j => rw [inputSet, e, reach_empty h] at hit; contradiction
    | succ i =>
      rw [red_only h U e] at p
      obtain ⟨a, b, _, _, len, q⟩ := shorten_point h p
      exact ⟨a+1, b, by omega, by omega, by rw [red_only h U e]; exact q⟩
  · cases j with
    | zero =>
      have hit := p.hit
      cases i with
      | zero => simp [inputSet, empty] at hit
      | succ i => rw [inputSet, e, reach_empty h] at hit; contradiction
    | succ j =>
      rw [blue_only h U e] at p
      obtain ⟨a, b, _, _, len, q⟩ := shorten_point h p
      exact ⟨a, b+1, by omega, by omega, by rw [blue_only h U e]; exact q⟩

end CommutingAction

/-- One active injection colour per channel saves a step.  The positive-state
    hypothesis is needed because a horizon of zero is not allowed. -/
theorem commuting_one_colour_bound {G : Graph n} {U : Inputs n m} (hn : 0 < n)
    (hc : CommutingPartial G) (one : ∀ r, (U r).blue = empty ∨ (U r).red = empty)
    (hr : LocallyReachable G U) : IsReachableIn G U n := by
  obtain ⟨_, h⟩ := hc
  obtain ⟨_, _, hr⟩ := hr
  refine ⟨hn, ?_⟩
  intro s
  obtain ⟨r, _, _, _, _, p⟩ := hr s
  obtain ⟨a, b, pos, le, q⟩ := CommutingAction.shorten_one_colour h (one r) p
  exact ⟨r, ⟨a, by omega⟩, ⟨b, by omega⟩, pos, le, q⟩

end ILR
