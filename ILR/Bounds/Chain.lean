import ILR.Bounds.Acyclic

/-
Sharpness for every positive dimension. An input edge starts at vertex zero;
all state edges are red and advance one place, so hitting vertex v costs
exactly v.val + 1. In particular, the final state forces horizon n.
-/
namespace ILR.Chain
def graph (n : Nat) : Graph n :=
  ⟨fun u v => decide (v.val = u.val+1), fun _ _ => false⟩

def src (n : Nat) : InputSupport n :=
  ⟨fun v => decide (v.val = 0), empty⟩

def inputs (n : Nat) : Inputs n 1 := fun _ => src n

theorem span {U : Support n} {i j a : Nat} {v : Fin n}
    (hu : ∀ z, U z = true → z.val = a) (w : Walk (graph n) U i j v) :
    a + i+j = v.val := by
  induction w with
  | start h => exact (hu _ h).symm
  | red _ h ih =>
    simp [graph] at h
    omega
  | blue _ h _ => simp [graph] at h

theorem dag (n : Nat) : IsAcyclic (graph n) := by
  intro v i j h w
  have ht := span (a := v.val) (U := single v)
    (by intro z hz; simp [single] at hz; subst z; rfl) w
  omega

theorem enter (i : Nat) (v : Fin n) (h : i = v.val) :
    Walk (graph n) (src n).red i 0 v := by
  induction i generalizing v with
  | zero => exact .start (by simp [src, ← h])
  | succ i ih =>
    let u : Fin n := ⟨i, by omega⟩
    exact .red (ih u rfl) (by simp [graph, u, ← h])

theorem time {i j : Nat} {v : Fin n} (w : InputWalk (graph n) (src n) i j v) :
    i+j = v.val+1 := by
  cases w with
  | red w =>
    have ht := span (a := 0) (by simp [src]) w
    omega
  | blue w =>
    have ht := span (a := 0) (by simp [src, empty]) w
    omega

theorem sharp (hn : 0 < n) (N : Nat) : IsReachableIn (graph n) (inputs n) N ↔ n ≤ N := by
  constructor
  · intro h
    let t : Fin n := ⟨n-1, by omega⟩
    obtain ⟨r, i, j, _, hlen, hp⟩ := h.2 t
    have ht := time ((inputSet_iff_walk (graph n) (src n) i.val j.val t).mp hp.hit)
    have hl : t.val = n-1 := rfl
    omega
  · intro h
    refine ⟨by omega, ?_⟩
    intro s
    refine ⟨0, ⟨s.val+1, by omega⟩, ⟨0, by omega⟩, ?_, ?_, ?_⟩
    · change 0 < s.val+1+0
      omega
    · change s.val+1+0 ≤ N
      omega
    · intro v
      change reachSet (graph n) s.val 0 (src n).red v = single s v
      by_cases hvs : v = s
      · subst v
        simpa [single] using (walk_sound _ _ (enter s.val s rfl))
      · have ht : reachSet (graph n) s.val 0 (src n).red v ≠ true := by
          intro hit
          have he := span (a := 0) (by simp [src]) (walk_complete _ _ _ _ _ hit)
          exact hvs (Fin.ext (by omega))
        simpa [single, hvs] using ht
end ILR.Chain
