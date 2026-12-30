import ILRMathlib.RealMatrixBridge

namespace ILR
/-- Nonnegative orthant including the unique point when the index is empty. -/
def orthant (V : Type) : Set (V → ℝ) := {x | ∀ v, 0 ≤ x v}

/-- For a nonnegative matrix, covering the orthant is equivalent to exact
equality between the image of nonnegative coefficients and the orthant. -/
theorem coneFull_iff_image {V C : Type} [Fintype C] (R : Matrix V C ℝ)
    (hR : ∀ v c, 0 ≤ R v c) :
    ConeFull (fun c v => R v c) ↔ R.mulVec '' orthant C = orthant V := by
  constructor
  · intro h
    apply Set.ext
    intro x
    constructor
    · rintro ⟨t, ht, rfl⟩ v
      exact Finset.sum_nonneg (fun c _ => mul_nonneg (hR v c) (ht c))
    · intro hx
      obtain ⟨t, ht, he⟩ := h x hx
      refine ⟨t, ht, ?_⟩
      funext v
      rw [← he v]
      exact Finset.sum_congr rfl (fun c _ => mul_comm _ _)
  · intro h x hx
    have hmem : x ∈ R.mulVec '' orthant C := by rw [h]; exact hx
    obtain ⟨t, ht, rfl⟩ := hmem
    refine ⟨t, ht, ?_⟩
    intro v
    exact Finset.sum_congr rfl (fun c _ => mul_comm _ _)
end ILR

namespace ILR.FMII
variable {n m : Nat}
/-- A literal image-of-the-orthant formulation, using the assembled block matrix. -/
theorem System.coneFull_iff_image (A : System n m) (N : Nat) :
    A.coneFull N ↔
    (A.horizonMatrix N).mulVec '' orthant (ColumnIndex m N) = orthant (Fin n) := by
  refine (A.coneFull_matrix N).trans (ILR.coneFull_iff_image _ ?_)
  intro v c
  rw [← A.horizonCol_eq]
  exact A.column_nonneg _ _ _ _

theorem System.image_iff_graph (A : System n m) (N : Nat) (hN : 0 < N) :
    (A.horizonMatrix N).mulVec '' orthant (ColumnIndex m N) = orthant (Fin n) ↔
    IsReachableIn A.graph A.inputs N :=
  (A.coneFull_iff_image N).symm.trans (A.cone_iff N hN)

/-- The zero-step matrix has no columns. It spans only the zero vector, so it
covers the entire orthant exactly in the empty-state-space case. -/
theorem System.zero_horizon_iff (A : System n m) : A.coneFull 0 ↔ n = 0 := by
  unfold System.coneFull
  rw [ILR.positive_cone_iff (A.horizonCol 0)
    (fun c => A.column_nonneg c.val.1 c.val.2.1.val c.val.2.2.val)]
  constructor
  · intro h
    by_contra hn
    obtain ⟨c, _⟩ := h ⟨0, Nat.pos_of_ne_zero hn⟩
    exact (Nat.not_le_of_lt c.property.1) c.property.2
  · intro hn
    subst n
    exact fun v => Fin.elim0 v
end ILR.FMII
