import ILR.GraphLemmas

namespace ILR

/-- Intrinsic DAG predicate: no nonempty labelled closed walk. -/
def IsAcyclic (G : Graph n) : Prop :=
  ∀ (v : Fin n) (i j : Nat), 0 < i+j → ¬ Walk G (single v) i j v

private def Covers (G : Graph n) (L : List (Fin n)) (v : Fin n) : Prop :=
  ∀ (u : Fin n) (i j : Nat), Walk G (single u) i j v → u ∈ L

private theorem Covers.here {G : Graph n} {L : List (Fin n)} {v : Fin n}
    (h : Covers G L v) : v ∈ L :=
  h v 0 0 (Walk.start (by simp [single]))

private theorem Walk.acyclic_length {G : Graph n} {U : Support n} {i j : Nat}
    {v : Fin n} (hd : IsAcyclic G) (w : Walk G U i j v) :
    ∀ L : List (Fin n), Covers G L v → i+j+1 ≤ L.length := by
  induction w with
  | start _ =>
    intro L h
    exact List.length_pos_of_mem h.here
  | @red i j u v _ he ih =>
    intro L h
    have hp : Covers G (L.erase v) u := by
      intro z a b wz
      have hn : z ≠ v := by
        intro eq
        subst z
        exact hd v (a+1) b (by omega) (.red wz he)
      exact (List.mem_erase_of_ne hn).mpr (h z (a+1) b (.red wz he))
    have ht := ih (L.erase v) hp
    rw [List.length_erase_of_mem h.here] at ht
    omega
  | @blue i j u v _ he ih =>
    intro L h
    have hp : Covers G (L.erase v) u := by
      intro z a b wz
      have hn : z ≠ v := by
        intro eq
        subst z
        exact hd v a (b+1) (by omega) (.blue wz he)
      exact (List.mem_erase_of_ne hn).mpr (h z a (b+1) (.blue wz he))
    have ht := ih (L.erase v) hp
    rw [List.length_erase_of_mem h.here] at ht
    omega

theorem Walk.lt_n {G : Graph n} {U : Support n} {i j : Nat} {v : Fin n}
    (hd : IsAcyclic G) (w : Walk G U i j v) : i+j+1 ≤ n := by
  have hc : Covers G (List.finRange n) v := by
    intro z a b _
    simp [List.finRange]
  simpa only [List.length_finRange] using (w.acyclic_length hd _ hc)

theorem InputWalk.le_n {G : Graph n} {U : InputSupport n} {i j : Nat} {v : Fin n}
    (hd : IsAcyclic G) (w : InputWalk G U i j v) : i+j ≤ n := by
  cases w with
  | red w => have ht := w.lt_n hd; omega
  | blue w => have ht := w.lt_n hd; omega

theorem acyclic_bound {G : Graph n} {U : Inputs n m} (hn : 0 < n)
    (hd : IsAcyclic G) (h : LocallyReachable G U) : IsReachableIn G U n := by
  obtain ⟨_, _, h⟩ := h
  refine ⟨hn, ?_⟩
  intro s
  obtain ⟨r, i, j, hpos, _, hp⟩ := h s
  have ht : i.val+j.val ≤ n :=
    ((inputSet_iff_walk G (U r) i.val j.val s).mp hp.hit).le_n hd
  exact ⟨r, ⟨i.val, by omega⟩, ⟨j.val, by omega⟩, hpos, ht, hp⟩

theorem acyclic_iff {G : Graph n} {U : Inputs n m} (hn : 0 < n)
    (hd : IsAcyclic G) : LocallyReachable G U ↔ IsReachableIn G U n :=
  ⟨acyclic_bound hn hd, fun h => ⟨n,h⟩⟩

/-- A state-only length cap, independent of the input. -/
def PathCap (G : Graph n) (H : Nat) : Prop :=
  ∀ (U : Support n) (i j : Nat) (v : Fin n), Walk G U i j v → i+j ≤ H

def HasLength (G : Graph n) (H : Nat) : Prop :=
  ∃ (U : Support n) (i j : Nat) (v : Fin n), Walk G U i j v ∧ i+j = H

private theorem max_length {G : Graph n} (hn : 0 < n) (K : Nat) (hc : PathCap G K) :
    ∃ H, H ≤ K ∧ PathCap G H ∧ HasLength G H := by
  induction K with
  | zero =>
    let v : Fin n := ⟨0, hn⟩
    exact ⟨0, Nat.le_refl _, hc, single v, 0, 0, v, .start (by simp [single]), rfl⟩
  | succ K ih =>
    by_cases h : HasLength G (K+1)
    · exact ⟨K+1, Nat.le_refl _, hc, h⟩
    · have hK : PathCap G K := by
        intro S i j v w
        have ht := hc S i j v w
        have hne : i+j ≠ K+1 := fun e => h ⟨S,i,j,v,w,e⟩
        omega
      obtain ⟨H,hle,cap,hit⟩ := ih hK
      exact ⟨H, by omega, cap, hit⟩

theorem pathCap_bound {G : Graph n} {U : Inputs n m} {H : Nat}
    (hc : PathCap G H) (h : LocallyReachable G U) : IsReachableIn G U (H+1) := by
  obtain ⟨_, _, h⟩ := h
  refine ⟨by omega, ?_⟩
  intro s
  obtain ⟨r,i,j,hpos,_,hp⟩ := h s
  have len : ∀ a b v, InputWalk G (U r) a b v → a+b ≤ H+1 := by
    intro a b v w
    cases w with
    | red w => have ht := hc _ _ _ _ w; omega
    | blue w => have ht := hc _ _ _ _ w; omega
  have ht := len _ _ s ((inputSet_iff_walk G (U r) i.val j.val s).mp hp.hit)
  exact ⟨r, ⟨i.val, by omega⟩, ⟨j.val, by omega⟩, hpos, ht, hp⟩

/-- H is a true maximum state-walk length. H+1 is a uniform horizon, not
necessarily the instance's minimal horizon. -/
theorem acyclic_exact_horizon {G : Graph n} (hn : 0 < n) (hd : IsAcyclic G) :
    ∃ H, H+1 ≤ n ∧ PathCap G H ∧ HasLength G H ∧
      ∀ (m : Nat) (U : Inputs n m), LocallyReachable G U ↔ IsReachableIn G U (H+1) := by
  have hc : PathCap G (n-1) := by
    intro S i j v w
    have ht := w.lt_n hd
    omega
  obtain ⟨H,hle,cap,hit⟩ := max_length hn _ hc
  exact ⟨H, by omega, cap, hit, fun _ _ => ⟨pathCap_bound cap, fun h => ⟨H+1,h⟩⟩⟩

end ILR
