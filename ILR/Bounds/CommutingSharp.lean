import ILR.Bounds.Commuting
import ILR.Bounds.Chain

/-!
An optimal example in every dimension n≥2. State n−1 has a red loop;
the other n−1 states form a red chain whose last state has no red successor.
Blue is the identity.  A *single* channel injects red at 0, blue everywhere.
-/
namespace ILR.CommutingSharp

def graph (n : Nat) : Graph n :=
  ⟨fun u v => decide ((u.val+1 = n ∧ v = u) ∨ (v.val = u.val+1 ∧ v.val+1 < n)),
   fun u v => decide (v = u)⟩

def src (n : Nat) : InputSupport n := ⟨fun u => decide (u.val = 0), fun _ => true⟩

def inputs (n : Nat) : Inputs n 1 := fun _ => src n

def red (n : Nat) : Option (Fin n) → Option (Fin n)
  | none => none
  | some u =>
    if u.val+1 = n then some u
    else if h : u.val+1+1 < n then some ⟨u.val+1, by omega⟩
    else none

def action (n : Nat) : CommutingAction (Fin n) where
  step a := if a then red n else id
  dead a := by cases a <;> rfl
  commute a b x := by cases a <;> cases b <;> rfl

theorem commuting (n : Nat) : CommutingPartial (graph n) := by
  refine ⟨action n, ?_, ?_⟩
  · intro u v
    simp only [graph, decide_eq_true_eq, action, ↓reduceIte, red]
    split
    · simp [Fin.ext_iff]; omega
    · split <;> simp [Fin.ext_iff] <;> omega
  · intro u v
    simp [graph, action, eq_comm]

theorem red_span {i j : Nat} {v : Fin n} (hn : 2 ≤ n)
    (w : Walk (graph n) (src n).red i j v) : v.val = i ∧ v.val+1 < n := by
  induction w with
  | start h => simp [src] at h; omega
  | red _ h ih => simp [graph, Fin.ext_iff] at h; omega
  | blue _ h ih => simp [graph, Fin.ext_iff] at h; omega

theorem blue_span {i j : Nat} {v : Fin n}
    (w : Walk (graph n) (src n).blue i j v) : v.val+1 = n ∨ i ≤ v.val := by
  induction w with
  | start _ => omega
  | red _ h ih => simp [graph, Fin.ext_iff] at h; omega
  | blue _ h ih => simp [graph, Fin.ext_iff] at h; omega

theorem red_path (v : Fin n) (i j : Nat) (hi : i = v.val) (hv : v.val+1 < n) :
    Walk (graph n) (src n).red i j v := by
  induction j with
  | zero =>
    induction i generalizing v with
    | zero => exact .start (by simp [src, ← hi])
    | succ i ih =>
      let u : Fin n := ⟨i, by omega⟩
      exact .red (ih u rfl (by simp [u]; omega)) (by simp [graph, u]; omega)
  | succ j ih => exact .blue ih (by simp [graph])

theorem blue_path (v : Fin n) (j : Nat) : Walk (graph n) (src n).blue 0 j v := by
  induction j with
  | zero => exact .start rfl
  | succ j ih => exact .blue ih (by simp [graph])

theorem last_path (z : Fin n) (hz : z.val+1 = n) (i : Nat) :
    Walk (graph n) (src n).blue i 0 z := by
  induction i with
  | zero => exact .start rfl
  | succ i ih => exact .red ih (by simp [graph, hz])

/-- A witness for the loop state cannot occur in the first n layers.
    Pure red misses it; every earlier cell with blue contains a chain state. -/
theorem lower (hn : 2 ≤ n) {N : Nat} (h : IsReachableIn (graph n) (inputs n) N) :
    n+1 ≤ N := by
  let z : Fin n := ⟨n-1, by omega⟩
  have hz : z.val+1 = n := by simp [z]; omega
  obtain ⟨r, i, j, _, len, p⟩ := h.2 z
  generalize hi : i.val = a at len p
  generalize hj : j.val = b at len p
  have no (v : Fin n) (hv : v.val+1 < n)
      (w : InputWalk (graph n) (src n) a b v) : False := by
    have hit : inputSet (graph n) (inputs n r) a b v = true :=
      inputWalk_sound _ _ w
    rw [p v] at hit
    have eq : v = z := by simpa [single] using hit
    omega
  by_cases large : n+1 ≤ N
  · exact large
  · exfalso
    cases inputWalk_complete (graph n) (src n) a b z p.hit with
    | red w => have := red_span hn w; omega
    | @blue a b v w =>
      cases a with
      | zero =>
        let u : Fin n := ⟨0, by omega⟩
        exact no u (by simp [u]; omega) (.blue (blue_path u b))
      | succ a =>
        let u : Fin n := ⟨a, by omega⟩
        have hu : u.val+1 < n := by simp [u]; omega
        exact no u hu (.red (red_path u a (b+1) rfl hu))

theorem upper (hn : 2 ≤ n) {N : Nat} (le : n+1 ≤ N) :
    IsReachableIn (graph n) (inputs n) N := by
  refine ⟨by omega, ?_⟩
  intro s
  by_cases hz : s.val+1 = n
  · refine ⟨0, ⟨n, by omega⟩, ⟨1, by omega⟩, ?_, le, ?_⟩
    · change 0 < n+1; omega
    intro v
    change inputSet (graph n) (src n) n 1 v = single s v
    apply Bool.eq_iff_iff.mpr
    rw [inputSet_iff_walk]
    simp only [single, decide_eq_true_eq]
    constructor
    · intro hw
      cases hw with
      | red w => have := red_span hn w; omega
      | blue w => have := blue_span w; omega
    · rintro rfl
      exact .blue (last_path _ hz n)
  · have hs : s.val+1 < n := by omega
    refine ⟨0, ⟨s.val+1, by omega⟩, ⟨0, by omega⟩, ?_, ?_, ?_⟩
    · change 0 < s.val+1+0; omega
    · change s.val+1+0 ≤ N; omega
    intro v
    change reachSet (graph n) s.val 0 (src n).red v = single s v
    apply Bool.eq_iff_iff.mpr
    rw [reachSet_iff_walk]
    simp only [single, decide_eq_true_eq]
    exact ⟨fun w => Fin.ext (red_span hn w).1, fun h => h.symm ▸ red_path s s.val 0 rfl hs⟩

theorem sharp (hn : 2 ≤ n) (N : Nat) :
    IsReachableIn (graph n) (inputs n) N ↔ n+1 ≤ N :=
  ⟨lower hn, upper hn⟩

example : ¬ IsReachableIn (graph 2) (inputs 2) 2 := by decide
example : IsReachableIn (graph 2) (inputs 2) 3 := by decide

end ILR.CommutingSharp

namespace ILR

/-- In dimension one, no graph hypotheses are needed. -/
theorem one_state_bound {G : Graph 1} {U : Inputs 1 m}
    (hr : LocallyReachable G U) : IsReachableIn G U 1 := by
  obtain ⟨_, _, hr⟩ := hr
  refine ⟨by decide, ?_⟩
  intro s
  have seed {S : Support 1} {i j} {v} (w : Walk G S i j v) : IsPoint S s := by
    have hit : ∃ z, S z = true := by
      induction w with
      | start h => exact ⟨_, h⟩
      | red _ _ ih => exact ih
      | blue _ _ ih => exact ih
    obtain ⟨z, hz⟩ := hit
    intro t
    have st : s = t := by omega
    have zt : z = t := by omega
    subst z
    subst s
    simp [hz, single]
  obtain ⟨r, i, j, _, _, p⟩ := hr s
  obtain ⟨i, j, w⟩ : ∃ i j, InputWalk G (U r) i j s :=
    ⟨i.val, j.val, inputWalk_complete _ _ _ _ _ p.hit⟩
  cases w with
  | red w => exact ⟨r, 1, 0, by decide, by decide, seed w⟩
  | blue w => exact ⟨r, 0, 1, by decide, by decide, seed w⟩

namespace Chain

def step (n : Nat) : Option (Fin n) → Option (Fin n)
  | none => none
  | some u => if h : u.val+1 < n then some ⟨u.val+1,h⟩ else none

def action (n : Nat) : CommutingAction (Fin n) where
  step a x := if a then step n x else none
  dead a := by cases a <;> rfl
  commute a b x := by cases a <;> cases b <;> rfl

theorem commuting (n : Nat) : CommutingPartial (graph n) := by
  refine ⟨action n, ?_, ?_⟩
  · intro u v
    simp only [graph, decide_eq_true_eq, action, ↓reduceIte, step]
    split <;> simp [Fin.ext_iff] <;> omega
  · intro u v
    simp [graph, action]

theorem one_colour_sharp (hn : 0 < n) :
    CommutingPartial (graph n) ∧
    (∀ r, (inputs n r).blue = empty) ∧
    (∀ N, IsReachableIn (graph n) (inputs n) N ↔ n ≤ N) :=
  ⟨commuting n, fun _ => rfl, sharp hn⟩

end Chain
end ILR
