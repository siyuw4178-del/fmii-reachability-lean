import ILR.Defs

namespace ILR

/-- Interface only. A later real-matrix module instantiates Model and ConeFull.
These fields are proof obligations for an instance, not results of this project.
Stage 4: prove nonnegative product and sum support; induct on the Hurwitz recurrence;
use nonnegative sums to extract a positive monomial column for every basis vector. -/
structure MatrixBridge (Model : Type) (n m : Nat) where
  graph : Model → Graph n
  inputs : Model → Inputs n m
  columnSupport : Model → Fin m → Nat → Nat → Support n
  coneFull : Model → Nat → Prop
  column_spec : ∀ A r i j v,
    columnSupport A r i j v = inputSet (graph A) (inputs A r) i j v
  cone_spec : ∀ A N, 0 < N →
    (coneFull A N ↔ IsReachableIn (graph A) (inputs A) N)

end ILR
