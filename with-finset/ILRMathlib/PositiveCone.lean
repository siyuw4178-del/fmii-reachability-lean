import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Positive cones of finite families, indexed column first. Neither the state
nor column type needs to be nonempty. -/

namespace ILR

variable {V C : Type} [Fintype C]

/-- Every nonnegative target is an honest nonnegative linear combination of the
columns of A. The same weight t c is used across all coordinates of column c. -/
def ConeFull (A : C → V → ℝ) : Prop :=
  ∀ x : V → ℝ, (∀ v, 0 ≤ x v) →
    ∃ t : C → ℝ, (∀ c, 0 ≤ t c) ∧ ∀ v, (∑ c, t c * A c v) = x v

/-- A nonnegative column family generates the whole nonnegative orthant exactly
when some column is supported on each individual coordinate, with positive
value there. The forward implication tests unit vectors; the reverse direction
rescales the chosen columns. -/
theorem positive_cone_iff [Fintype V] (A : C → V → ℝ) (h : ∀ c v, 0 ≤ A c v) :
    ConeFull A ↔ ∀ v, ∃ c, ∀ w, 0 < A c w ↔ w = v := by
  classical
  constructor
  · intro hfull v
    obtain ⟨t, ht, he⟩ := hfull (fun w => if w = v then 1 else 0)
      (by intro w; by_cases hh : w = v <;> simp [hh])
    have hp : ∃ c, 0 < t c * A c v := by
      apply Classical.byContradiction
      intro hn
      have hz : (∑ c, t c * A c v) = 0 := by
        apply Finset.sum_eq_zero
        intro c _
        exact le_antisymm (le_of_not_gt (fun hc => hn ⟨c, hc⟩))
          (mul_nonneg (ht c) (h c v))
      rw [he, if_pos rfl] at hz
      exact one_ne_zero hz
    obtain ⟨c, hc⟩ := hp
    have htpos : 0 < t c := by
      apply lt_of_le_of_ne (ht c)
      intro hz
      rw [← hz, zero_mul] at hc
      exact (lt_irrefl _) hc
    refine ⟨c, ?_⟩
    intro w
    constructor
    · intro hw
      apply Classical.byContradiction
      intro hne
      have hle : t c * A c w ≤ ∑ b, t b * A b w :=
        Finset.single_le_sum (f := fun b => t b * A b w)
          (fun b _ => mul_nonneg (ht b) (h b w)) (Finset.mem_univ c)
      rw [he, if_neg hne] at hle
      exact (not_lt_of_ge hle) (mul_pos htpos hw)
    · rintro rfl
      apply lt_of_le_of_ne (h c w)
      intro hz
      rw [← hz, mul_zero] at hc
      exact (lt_irrefl _) hc
  · intro haxis x hx
    let f (v : V) := Classical.choose (haxis v)
    have hf (v w : V) : 0 < A (f v) w ↔ w = v :=
      Classical.choose_spec (haxis v) w
    let t (c : C) := ∑ v : V, if f v = c then x v / A (f v) v else 0
    refine ⟨t, ?_, ?_⟩
    · intro c
      apply Finset.sum_nonneg
      intro v _
      split
      · exact div_nonneg (hx v) (h (f v) v)
      · exact le_rfl
    · intro w
      simp only [t, Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [Finset.sum_eq_single w]
      · exact div_mul_cancel₀ _ (ne_of_gt ((hf w w).mpr rfl))
      · intro v _ hv
        have hz : A (f v) w = 0 :=
          le_antisymm (le_of_not_gt (fun hw => hv ((hf v w).mp hw).symm))
            (h (f v) w)
        rw [hz, mul_zero]
      · intro hn
        exact False.elim (hn (Finset.mem_univ _))

end ILR

