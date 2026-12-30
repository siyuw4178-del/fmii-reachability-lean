import Lean

namespace ILR

/-- Executable finite subset of Fin n, stored as a Boolean characteristic function. -/
abbrev Support (n : Nat) := Fin n → Bool

structure Graph (n : Nat) where
  red : Fin n → Fin n → Bool
  blue : Fin n → Fin n → Bool

structure InputSupport (n : Nat) where
  red : Support n
  blue : Support n

abbrev Inputs (n m : Nat) := Fin m → InputSupport n

def empty : Support n := fun _ => false
def union (S T : Support n) : Support n := fun v => S v || T v
def single (u : Fin n) : Support n := fun v => decide (v = u)

def post (edge : Fin n → Fin n → Bool) (S : Support n) : Support n :=
  fun v => (List.finRange n).any fun u => S u && edge u v

/-- State-only paths, with i red and j blue edges. The input edge is not included.
Nested Nat.rec makes this transparent to kernel decide. -/
def reachSet (G : Graph n) (i j : Nat) (U : Support n) : Support n :=
  (Nat.rec (motive := fun _ => Nat → Support n)
    (fun j => Nat.rec U (fun _ S => post G.blue S) j)
    (fun _ prev j =>
      Nat.rec (post G.red (prev 0))
        (fun k S => union (post G.red (prev (k+1))) (post G.blue S)) j)
    i) j

@[simp] theorem reach_zero_zero (G : Graph n) (U : Support n) :
    reachSet G 0 0 U = U := rfl

@[simp] theorem reach_red (G : Graph n) (i : Nat) (U : Support n) :
    reachSet G (i+1) 0 U = post G.red (reachSet G i 0 U) := rfl

@[simp] theorem reach_blue (G : Graph n) (j : Nat) (U : Support n) :
    reachSet G 0 (j+1) U = post G.blue (reachSet G 0 j U) := rfl

@[simp] theorem reach_mixed (G : Graph n) (i j : Nat) (U : Support n) :
    reachSet G (i+1) (j+1) U =
      union (post G.red (reachSet G i (j+1) U))
            (post G.blue (reachSet G (i+1) j U)) := rfl

/-- Input-to-state response. One input edge is included, and the two injection
colors of the same channel are united at a shared grid cell. -/
def inputSet (G : Graph n) (U : InputSupport n) : Nat → Nat → Support n
  | 0, 0 => empty
  | i+1, 0 => reachSet G i 0 U.red
  | 0, j+1 => reachSet G 0 j U.blue
  | i+1, j+1 => union (reachSet G i (j+1) U.red) (reachSet G (i+1) j U.blue)

def IsPoint (S : Support n) (s : Fin n) : Prop :=
  ∀ v : Fin n, S v = single s v

/-- Positive horizon, as in the paper. Matrix-cone agreement is a later layer. -/
def IsReachableIn (G : Graph n) (U : Inputs n m) (N : Nat) : Prop :=
  0 < N ∧ ∀ s : Fin n, ∃ (r : Fin m) (i j : Fin (N+1)),
    0 < i.val+j.val ∧ i.val+j.val ≤ N ∧
    IsPoint (inputSet G (U r) i.val j.val) s

def LocallyReachable (G : Graph n) (U : Inputs n m) : Prop :=
  ∃ N, IsReachableIn G U N

instance instDecidableIsPoint (S : Support n) (s : Fin n) : Decidable (IsPoint S s) :=
  inferInstanceAs (Decidable (∀ v : Fin n, S v = single s v))

private instance existsFinDecidable {q : Nat} (P : Fin q → Prop) [DecidablePred P] :
    Decidable (∃ v, P v) :=
  decidable_of_iff ((List.finRange q).any (fun v => decide (P v)) = true)
    (by simp [List.finRange])

instance instDecidableIsReachableIn (G : Graph n) (U : Inputs n m) (N : Nat) :
    Decidable (IsReachableIn G U N) := by
  unfold IsReachableIn
  infer_instance

end ILR
