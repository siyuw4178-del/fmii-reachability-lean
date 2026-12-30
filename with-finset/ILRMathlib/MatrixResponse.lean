import ILR.MatrixBridge
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators

namespace ILR.FMII

abbrev Vec (n : Nat) := Fin n → ℝ
abbrev Mat (n m : Nat) := Matrix (Fin n) (Fin m) ℝ

structure System (n m : Nat) where
  A₁ : Mat n n
  A₂ : Mat n n
  B₁ : Mat n m
  B₂ : Mat n m
  A₁_nonneg : ∀ v u, 0 ≤ A₁ v u
  A₂_nonneg : ∀ v u, 0 ≤ A₂ v u
  B₁_nonneg : ∀ v r, 0 ≤ B₁ v r
  B₂_nonneg : ∀ v r, 0 ≤ B₂ v r

noncomputable def support (z : Vec n) : Support n :=
  fun v => decide (0 < z v)

noncomputable def System.graph (A : System n m) : Graph n where
  red u v := decide (0 < A.A₁ v u)
  blue u v := decide (0 < A.A₂ v u)

noncomputable def System.inputs (A : System n m) : Inputs n m :=
  fun r => ⟨support (fun v => A.B₁ v r), support (fun v => A.B₂ v r)⟩

noncomputable def act (A : Mat n n) (z : Vec n) : Vec n :=
  fun v => ∑ u, A v u * z u

private theorem act_nonneg (A : Mat n n) (z : Vec n)
    (hA : ∀ v u, 0 ≤ A v u) (hz : ∀ u, 0 ≤ z u) :
    ∀ v, 0 ≤ act A z v := by
  intro v
  exact Finset.sum_nonneg (fun u _ => mul_nonneg (hA v u) (hz u))

private theorem sum_pos_iff {f : Fin n → ℝ} (hf : ∀ u, 0 ≤ f u) :
    0 < ∑ u, f u ↔ ∃ u, 0 < f u := by
  constructor
  · intro h
    by_contra hn
    have hz : ∀ u, f u = 0 := fun u =>
      le_antisymm (le_of_not_gt (fun hu => hn ⟨u,hu⟩)) (hf u)
    simp [hz] at h
  · rintro ⟨u, hu⟩
    exact lt_of_lt_of_le hu (Finset.single_le_sum (fun w _ => hf w) (Finset.mem_univ u))

private theorem support_act (A : Mat n n) (z : Vec n)
    (hA : ∀ v u, 0 ≤ A v u) (hz : ∀ u, 0 ≤ z u) :
    support (act A z) = post (fun u v => decide (0 < A v u)) (support z) := by
  funext v
  apply Bool.eq_iff_iff.mpr
  simp [support, act, sum_pos_iff (fun u => mul_nonneg (hA v u) (hz u)), post, List.finRange]
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨u, pos_of_mul_pos_right hu (hA v u), pos_of_mul_pos_left hu (hz u)⟩
  · rintro ⟨u, hu, hv⟩
    exact ⟨u, mul_pos hv hu⟩

private theorem support_add (z w : Vec n) (hz : ∀ u, 0 ≤ z u)
    (hw : ∀ u, 0 ≤ w u) :
    support (fun v => z v + w v) = union (support z) (support w) := by
  funext v
  apply Bool.eq_iff_iff.mpr
  simp only [support, union, Bool.or_eq_true_iff, decide_eq_true_eq]
  have h₁ := hz v
  have h₂ := hw v
  constructor <;> intro h
  · by_cases z v > 0
    · exact Or.inl ‹z v > 0›
    · right
      exact lt_of_not_ge (fun h' => (not_lt_of_ge (add_nonpos (le_of_not_gt ‹¬ z v > 0›) h')) h)
  · rcases h with h | h
    · exact add_pos_of_pos_of_nonneg h h₂
    · exact add_pos_of_nonneg_of_pos h₁ h

/-- Hurwitz matrix applied to a column vector: T₀₀ z = z, and the two
predecessors contribute by left multiplication. -/
noncomputable def propagate (A : System n m) (z : Vec n) : Nat → Nat → Vec n
  | 0, 0 => z
  | i+1, 0 => act A.A₁ (propagate A z i 0)
  | 0, j+1 => act A.A₂ (propagate A z 0 j)
  | i+1, j+1 => fun v =>
      act A.A₁ (propagate A z i (j+1)) v +
      act A.A₂ (propagate A z (i+1) j) v
termination_by i j => i+j

theorem propagate_nonneg (A : System n m) (z : Vec n) (hz : ∀ u, 0 ≤ z u)
    (i j : Nat) : ∀ v, 0 ≤ propagate A z i j v := by
  match i, j with
  | 0, 0 => simpa [propagate] using hz
  | i+1, 0 =>
    simpa only [propagate] using
      act_nonneg _ _ A.A₁_nonneg (propagate_nonneg A z hz i 0)
  | 0, j+1 =>
    simpa only [propagate] using
      act_nonneg _ _ A.A₂_nonneg (propagate_nonneg A z hz 0 j)
  | i+1, j+1 =>
    intro v
    rw [propagate]
    exact add_nonneg (act_nonneg _ _ A.A₁_nonneg (propagate_nonneg A z hz i (j+1)) v)
      (act_nonneg _ _ A.A₂_nonneg (propagate_nonneg A z hz (i+1) j) v)
termination_by i+j

theorem propagate_support (A : System n m) (z : Vec n) (hz : ∀ u, 0 ≤ z u)
    (i j : Nat) : support (propagate A z i j) = reachSet A.graph i j (support z) := by
  match i, j with
  | 0, 0 => simp [propagate]
  | i+1, 0 =>
    rw [propagate, reach_red, support_act _ _ A.A₁_nonneg (propagate_nonneg A z hz i 0),
      propagate_support A z hz i 0]
    rfl
  | 0, j+1 =>
    rw [propagate, reach_blue, support_act _ _ A.A₂_nonneg (propagate_nonneg A z hz 0 j),
      propagate_support A z hz 0 j]
    rfl
  | i+1, j+1 =>
    rw [propagate, reach_mixed,
      support_add _ _ (act_nonneg _ _ A.A₁_nonneg (propagate_nonneg A z hz i (j+1)))
        (act_nonneg _ _ A.A₂_nonneg (propagate_nonneg A z hz (i+1) j)),
      support_act _ _ A.A₁_nonneg (propagate_nonneg A z hz i (j+1)),
      support_act _ _ A.A₂_nonneg (propagate_nonneg A z hz (i+1) j),
      propagate_support A z hz i (j+1), propagate_support A z hz (i+1) j]
    rfl
termination_by i+j

/-- A single column of the FM-II response. Both input colors have one shared
coefficient, so their nonnegative responses are added before taking support. -/
noncomputable def System.column (A : System n m) (r : Fin m) : Nat → Nat → Vec n
  | 0, 0 => fun _ => 0
  | i+1, 0 => propagate A (fun v => A.B₁ v r) i 0
  | 0, j+1 => propagate A (fun v => A.B₂ v r) 0 j
  | i+1, j+1 => fun v =>
      propagate A (fun u => A.B₁ u r) i (j+1) v +
      propagate A (fun u => A.B₂ u r) (i+1) j v

theorem System.column_nonneg (A : System n m) (r : Fin m) (i j : Nat) :
    ∀ v, 0 ≤ A.column r i j v := by
  intro v
  cases i <;> cases j
  · exact le_refl 0
  · exact propagate_nonneg A _ (fun u => A.B₂_nonneg u r) _ _ v
  · exact propagate_nonneg A _ (fun u => A.B₁_nonneg u r) _ _ v
  · exact add_nonneg (propagate_nonneg A _ (fun u => A.B₁_nonneg u r) _ _ v)
      (propagate_nonneg A _ (fun u => A.B₂_nonneg u r) _ _ v)

theorem System.column_support (A : System n m) (r : Fin m) (i j : Nat) :
    support (A.column r i j) = inputSet A.graph (A.inputs r) i j := by
  cases i <;> cases j
  · funext v
    simp [System.column, support, inputSet, empty]
  · exact propagate_support A _ (fun u => A.B₂_nonneg u r) _ _
  · exact propagate_support A _ (fun u => A.B₁_nonneg u r) _ _
  · rw [System.column, inputSet, support_add _ _
      (propagate_nonneg A _ (fun u => A.B₁_nonneg u r) _ _)
      (propagate_nonneg A _ (fun u => A.B₂_nonneg u r) _ _),
      propagate_support A _ (fun u => A.B₁_nonneg u r) _ _,
      propagate_support A _ (fun u => A.B₂_nonneg u r) _ _]
    rfl

open scoped Matrix

/-- The usual FM-II transition matrix T (negative coordinates are represented
by the separate boundary cases). -/
noncomputable def System.transition (A : System n m) : Nat → Nat → Mat n n
  | 0, 0 => 1
  | i+1, 0 => A.A₁ * A.transition i 0
  | 0, j+1 => A.A₂ * A.transition 0 j
  | i+1, j+1 => A.A₁ * A.transition i (j+1) + A.A₂ * A.transition (i+1) j
termination_by i j => i+j

theorem propagate_eq_mulVec (A : System n m) (z : Vec n) (i j : Nat) :
    propagate A z i j = (A.transition i j).mulVec z := by
  match i, j with
  | 0, 0 => simp [propagate, System.transition]
  | i+1, 0 =>
    rw [propagate, System.transition, ← Matrix.mulVec_mulVec, propagate_eq_mulVec A z i 0]
    rfl
  | 0, j+1 =>
    rw [propagate, System.transition, ← Matrix.mulVec_mulVec, propagate_eq_mulVec A z 0 j]
    rfl
  | i+1, j+1 =>
    rw [propagate, System.transition, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, propagate_eq_mulVec A z i (j+1), propagate_eq_mulVec A z (i+1) j]
    rfl
termination_by i+j

/-- Conventional matrix for a single nonnegative input displacement. -/
noncomputable def System.response (A : System n m) : Nat → Nat → Mat n m
  | 0, 0 => 0
  | i+1, 0 => A.transition i 0 * A.B₁
  | 0, j+1 => A.transition 0 j * A.B₂
  | i+1, j+1 => A.transition i (j+1) * A.B₁ + A.transition (i+1) j * A.B₂

theorem System.column_eq_response (A : System n m) (r : Fin m) (i j : Nat) (v : Fin n) :
    A.column r i j v = A.response i j v r := by
  cases i <;> cases j <;> simp only [System.column, System.response, propagate_eq_mulVec] <;> rfl

end ILR.FMII

