import Lean

/-!
The short-word lemma for commuting partial functions.  A dead state is added,
but is not counted in the bound.  Counts of BOTH letters can only decrease.
No hypotheses about the size or shape of the initial support are needed.
-/
namespace ILR

structure CommutingAction (α : Type) where
  step : Bool → Option α → Option α
  dead : ∀ a, step a none = none
  commute : ∀ a b x, step a (step b x) = step b (step a x)

namespace CommutingAction
variable {α : Type} (F : CommutingAction α)

/-- Apply the letters in list order. -/
def run : List Bool → Option α → Option α
  | [], x => x
  | a :: w, x => run w (F.step a x)

@[simp] theorem run_nil (x : Option α) : F.run [] x = x := rfl
@[simp] theorem run_cons (a : Bool) (w : List Bool) (x : Option α) :
    F.run (a :: w) x = F.run w (F.step a x) := rfl

@[simp] theorem run_dead (w : List Bool) : F.run w none = none := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [run_cons, F.dead, ih]

theorem run_append (s t : List Bool) (x : Option α) :
    F.run (s ++ t) x = F.run t (F.run s x) := by
  induction s generalizing x with
  | nil => rfl
  | cons a s ih => simp only [List.cons_append, run_cons, ih]

theorem run_step (w : List Bool) (a : Bool) (x : Option α) :
    F.run w (F.step a x) = F.step a (F.run w x) := by
  induction w generalizing x with
  | nil => rfl
  | cons b w ih => rw [run_cons, run_cons, F.commute b a, ih]

def Closed (D : List (Option α)) : Prop :=
  ∀ (a : Bool) (z : Option α), z ∈ D → F.step a z ∈ D

theorem run_mem {D : List (Option α)} (c : F.Closed D) (w : List Bool)
    {x : Option α} (h : x ∈ D) : F.run w x ∈ D := by
  induction w generalizing x with
  | nil => exact h
  | cons a w ih => exact ih (c a x h)

/-- Delete loops on a live path. The list D need not be duplicate-free.
    We retain 'none' in D, so a length l simple path costs l+2 entries. -/
private theorem short_path [DecidableEq α] (D : List (Option α))
    (d : none ∈ D) (w : List Bool) (x : Option α)
    (live : F.run w x ≠ none)
    (inside : ∀ l r, w = l ++ r → F.run l x ∈ D) :
    ∃ v : List Bool, v.length + 2 ≤ D.length ∧
      (∀ b : Bool, v.count b ≤ w.count b) ∧ F.run v x = F.run w x := by
  have hx : x ∈ D := inside [] w rfl
  have ne : none ≠ x := by
    intro h
    rw [← h, run_dead] at live
    exact live rfl
  have dn := (List.mem_erase_of_ne ne).mpr d
  have de := List.length_erase_of_mem hx
  cases w with
  | nil =>
    have hp := List.length_pos_of_mem dn
    exact ⟨[], by simp; omega, fun _ => Nat.le_refl _, rfl⟩
  | cons a w =>
    by_cases ret : ∃ l r, w = l ++ r ∧ F.run l (F.step a x) = x
    · obtain ⟨l, r, h, back⟩ := ret
      have eq : F.run (a :: w) x = F.run r x := by
        rw [run_cons, h, run_append, back]
      have ir : ∀ l' r', r = l' ++ r' → F.run l' x ∈ D := by
        intro l' r' hr
        have hit := inside (a :: l ++ l') r' (by simp [h, hr])
        simpa only [run_cons, run_append, back] using hit
      obtain ⟨v, len, cnt, ev⟩ := short_path D d r x (eq ▸ live) ir
      refine ⟨v, len, ?_, ev.trans eq.symm⟩
      intro b
      have hv := cnt b
      rw [h, List.count_cons, List.count_append]
      omega
    · have ir : ∀ l r, w = l ++ r → F.run l (F.step a x) ∈ D.erase x := by
        intro l r h
        have no : F.run l (F.step a x) ≠ x := fun e => ret ⟨l, r, h, e⟩
        exact (List.mem_erase_of_ne no).mpr (inside (a :: l) r (by simp [h]))
      obtain ⟨v, len, cnt, ev⟩ := short_path _ dn w (F.step a x) live ir
      refine ⟨a :: v, by rw [List.length_cons]; omega, ?_, ev⟩
      intro b
      rw [List.count_cons, List.count_cons]
      exact Nat.add_le_add_right (cnt b) _
termination_by w.length
decreasing_by all_goals simp_wf; simp_all <;> omega

private theorem inj_run {D : List (Option α)} (cl : F.Closed D) (w : List Bool)
    (inj : ∀ a ∈ w, ∀ x ∈ D, ∀ y ∈ D, F.step a x = F.step a y → x = y)
    {x y : Option α} (hx : x ∈ D) (hy : y ∈ D)
    (h : F.run w x = F.run w y) : x = y := by
  induction w generalizing x y with
  | nil => exact h
  | cons a w ih =>
    apply inj a (by simp) x hx y hy
    exact ih (fun b hb => inj b (List.mem_cons_of_mem _ hb)) (cl a x hx) (cl a y hy) h

/-- Shortening retains the entire preimages of both the target and the dead state.
If a used letter has a collision, commute it to the front; its image is an
invariant domain represented with one fewer entry. Otherwise injectivity
reduces the problem to loop deletion for the single surviving start vertex. -/
theorem shorten [DecidableEq α] (D : List (Option α)) (d : none ∈ D)
    (cl : F.Closed D) (w : List Bool) (x : Option α) (hx : x ∈ D)
    (live : F.run w x ≠ none) :
    ∃ v : List Bool, v.length + 2 ≤ D.length ∧
      (∀ b : Bool, v.count b ≤ w.count b) ∧
      ∀ z ∈ D, (F.run w z = none ∨ F.run w z = F.run w x) → F.run v z = F.run w z := by
  by_cases bad : ∃ a ∈ w, ∃ u ∈ D, ∃ t ∈ D, F.step a u = F.step a t ∧ u ≠ t
  · obtain ⟨a, ha, u, hu, t, ht, he, ne⟩ := bad
    obtain ⟨l, r, hw⟩ := List.append_of_mem ha
    let E := (D.erase u).map (F.step a)
    have toE : ∀ z ∈ D, F.step a z ∈ E := by
      intro z hz
      apply List.mem_map.mpr
      by_cases h : z = u
      · exact ⟨t, (List.mem_erase_of_ne (Ne.symm ne)).mpr ht, he.symm.trans (by rw [h])⟩
      · exact ⟨z, (List.mem_erase_of_ne h).mpr hz, rfl⟩
    have de : none ∈ E := F.dead a ▸ toE none d
    have ce : F.Closed E := by
      intro b z hz
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
      rw [F.commute b a]
      exact toE _ (cl b y (List.mem_of_mem_erase hy))
    have eq (z : Option α) : F.run w z = F.run (l ++ r) (F.step a z) := by
      rw [hw, run_append, run_cons, run_append, run_step _ l]
    obtain ⟨v, len, cnt, ev⟩ :=
      shorten E de ce (l ++ r) (F.step a x) (toE x hx) ((eq x) ▸ live)
    refine ⟨a :: v, ?_, ?_, ?_⟩
    · simp only [E, List.length_map, List.length_erase_of_mem hu] at len
      rw [List.length_cons]
      omega
    · intro b
      have h := cnt b
      rw [List.count_append] at h
      rw [hw, List.count_cons, List.count_append, List.count_cons]
      omega
    · intro z hz hh
      rw [run_cons, eq]
      apply ev _ (toE z hz)
      rwa [eq z, eq x] at hh
  · have inj : ∀ a ∈ w, ∀ u ∈ D, ∀ t ∈ D, F.step a u = F.step a t → u = t := by
      intro a ha u hu t ht he
      exact Classical.byContradiction (fun ne => bad ⟨a, ha, u, hu, t, ht, he, ne⟩)
    obtain ⟨v, len, cnt, ev⟩ := F.short_path D d w x live (fun l _ _ => F.run_mem cl l hx)
    refine ⟨v, len, cnt, ?_⟩
    intro z hz hh
    rcases hh with h | h
    · have hzn := F.inj_run cl w inj hz d (h.trans (F.run_dead w).symm)
      rw [hzn, run_dead, run_dead]
    · have hzx := F.inj_run cl w inj hz hx h
      rw [hzx]
      exact ev
termination_by w.length
decreasing_by simp [hw]

end CommutingAction
end ILR
