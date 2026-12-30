import ILR.GraphLemmas

namespace ILR

/-- A DAG certificate with ranks in [0,H]. Parallel differently coloured edges
are allowed; a self-loop cannot satisfy strict increase. -/
structure Ranking (G : Graph n) (H : Nat) where
  rank : Fin n → Nat
  capped : ∀ v, rank v ≤ H
  redRise : ∀ {u v}, G.red u v = true → rank u < rank v
  blueRise : ∀ {u v}, G.blue u v = true → rank u < rank v

theorem Walk.length_le_rank {G : Graph n} {U : Support n} {H i j : Nat} {v : Fin n}
    (C : Ranking G H) (w : Walk G U i j v) : i+j ≤ C.rank v := by
  induction w with
  | start _ => simp
  | red _ he ih =>
    have h := C.redRise he
    omega
  | blue _ he ih =>
    have h := C.blueRise he
    omega

theorem InputWalk.length_le {G : Graph n} {U : InputSupport n} {H i j : Nat}
    {v : Fin n} (C : Ranking G H) (w : InputWalk G U i j v) : i+j ≤ H+1 := by
  cases w with
  | red w =>
    have h₁ := w.length_le_rank C
    have h₂ := C.capped v
    omega
  | blue w =>
    have h₁ := w.length_le_rank C
    have h₂ := C.capped v
    omega

theorem inputSet_length_le {G : Graph n} (C : Ranking G H) {U : InputSupport n}
    {i j : Nat} {v : Fin n} (hv : inputSet G U i j v = true) : i+j ≤ H+1 :=
  ((inputSet_iff_walk G U i j v).mp hv).length_le C

theorem rankedDAG_bound {G : Graph n} {U : Inputs n m} (C : Ranking G H)
    (h : LocallyReachable G U) : IsReachableIn G U (H+1) := by
  obtain ⟨N, _, h⟩ := h
  refine ⟨by omega, ?_⟩
  intro s
  obtain ⟨r,i,j,hpos,_,hp⟩ := h s
  have ht : i.val+j.val ≤ H+1 := inputSet_length_le C hp.hit
  exact ⟨r, ⟨i.val, by omega⟩, ⟨j.val, by omega⟩, hpos, ht, hp⟩

theorem rankedDAG_iff {G : Graph n} {U : Inputs n m} (C : Ranking G H) :
    LocallyReachable G U ↔ IsReachableIn G U (H+1) :=
  ⟨rankedDAG_bound C, fun h => ⟨H+1,h⟩⟩

/-- A supplied topological labelling by Fin n gives the n-step bound. -/
def Ranking.ofOrder {G : Graph n} (order : Fin n → Fin n)
    (hr : ∀ {u v}, G.red u v = true → (order u).val < (order v).val)
    (hb : ∀ {u v}, G.blue u v = true → (order u).val < (order v).val) :
    Ranking G (n-1) where
  rank v := (order v).val
  capped v := by have h := (order v).isLt; omega
  redRise := hr
  blueRise := hb

theorem DAG_bound_n {G : Graph n} {U : Inputs n m} (hn : 0 < n)
    (order : Fin n → Fin n)
    (hr : ∀ {u v}, G.red u v = true → (order u).val < (order v).val)
    (hb : ∀ {u v}, G.blue u v = true → (order u).val < (order v).val)
    (h : LocallyReachable G U) : IsReachableIn G U n := by
  have he : n-1+1=n := by omega
  simpa only [he] using (rankedDAG_bound (Ranking.ofOrder order hr hb) h)

end ILR
