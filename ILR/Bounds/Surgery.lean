import ILR.GraphLemmas

/-!
Walk surgery for FM-II. The abstract theorem only requires a shortening
operation and a competitor-lifting operation, not an SCC decomposition.
These operations act on walks *including* the first input edge.

The last section packages a common displacement (p,q) of total length
P = p+q, with threshold a+h*P (h≥1).  Only coordinates and endpoints
matter; competitors need not follow the same route as the witness.
-/
namespace ILR

theorem inputPoint_iff {G : Graph n} {U : InputSupport n} {i j : Nat} {s : Fin n} :
    IsPoint (inputSet G U i j) s ↔
      InputWalk G U i j s ∧ (∀ v, InputWalk G U i j v → v = s) := by
  constructor
  · intro p
    refine ⟨inputWalk_complete G U i j s p.hit, ?_⟩
    intro v w
    have hit := inputWalk_sound G U w
    rw [p v] at hit
    simpa [single] using hit
  · rintro ⟨hit, only⟩ v
    apply Bool.eq_iff_iff.mpr
    rw [inputSet_iff_walk]
    simp only [single, decide_eq_true_eq]
    exact ⟨only v, fun h => h.symm ▸ hit⟩

namespace Surgery

variable {n m : Nat} {G : Graph n} {U : InputSupport n} {A : Inputs n m}
    {s : Fin n} {C a h p q : Nat}

/-- General interface. The coordinate loss may depend on the selected
    endpoint and witness. Every competing endpoint at the chosen smaller
    cell must lift to the original cell of the same channel. -/
def Compressible (G : Graph n) (U : InputSupport n) (C : Nat) : Prop :=
  ∀ i j s, C < i+j → IsPoint (inputSet G U i j) s →
    ∃ b c : Nat, b ≤ i ∧ c ≤ j ∧ 0 < b+c ∧ b+c < i+j ∧
      InputWalk G U b c s ∧ (∀ v, InputWalk G U b c v → InputWalk G U i j v)

theorem decrease (hc : Compressible G U C) {i j : Nat}
    (big : C < i+j) (pt : IsPoint (inputSet G U i j) s) :
    ∃ b c : Nat, b ≤ i ∧ c ≤ j ∧ 0 < b+c ∧ b+c < i+j ∧ IsPoint (inputSet G U b c) s := by
  obtain ⟨b, c, bi, cj, hp, lt, w, lift⟩ := hc i j s big pt
  exact ⟨b, c, bi, cj, hp, lt, inputPoint_iff.mpr
    ⟨w, fun v e => (inputPoint_iff.mp pt).2 v (lift v e)⟩⟩

/-- Exact cell compression, retaining the original channel and decreasing
    neither of the target guarantees (hit and exclusion). -/
theorem shorten (hc : Compressible G U C) (i j : Nat) (pos : 0 < i+j)
    (pt : IsPoint (inputSet G U i j) s) :
    ∃ b c : Nat, b ≤ i ∧ c ≤ j ∧ 0 < b+c ∧ b+c ≤ C ∧ IsPoint (inputSet G U b c) s := by
  by_cases big : C < i+j
  · obtain ⟨b, c, bi, cj, hp, lt, e⟩ := decrease hc big pt
    obtain ⟨d, f, db, fc, hp', le, pf⟩ := shorten hc b c hp e
    exact ⟨d, f, by omega, by omega, hp', le, pf⟩
  · exact ⟨i, j, Nat.le_refl _, Nat.le_refl _, pos, by omega, pt⟩
termination_by i+j

/-- A shortest positive witness exists and lies inside the finite triangle.
    The minimality quantifier ranges over all channels and all grid cells. -/
def FirstHit (G : Graph n) (A : Inputs n m) (s : Fin n) (t : Nat) : Prop :=
  (∃ r i j, 0 < i+j ∧ i+j = t ∧ IsPoint (inputSet G (A r) i j) s) ∧
   ∀ r i j, 0 < i+j → IsPoint (inputSet G (A r) i j) s → t ≤ i+j

private theorem least_positive {P : Nat → Prop} (t : Nat) (ht : P t) :
    ∃ u, P u ∧ ∀ v, P v → u ≤ v := by
  by_cases smaller : ∃ v, P v ∧ v < t
  · obtain ⟨v, hv, lt⟩ := smaller
    exact least_positive v hv
  · exact ⟨t, ht, fun v hv => Nat.le_of_not_gt (fun e => smaller ⟨v,hv,e⟩)⟩
termination_by t

theorem first_hit (hc : ∀ r, Compressible G (A r) C) (hr : LocallyReachable G A)
    (s : Fin n) : ∃ t, 0 < t ∧ t ≤ C ∧ FirstHit G A s t := by
  obtain ⟨_, _, all⟩ := hr
  obtain ⟨r, i, j, hp, _, p⟩ := all s
  let P (t : Nat) := ∃ r i j, 0 < i+j ∧ i+j = t ∧ IsPoint (inputSet G (A r) i j) s
  have h₀ : P (i.val+j.val) := ⟨r,i.val,j.val,hp,rfl,p⟩
  obtain ⟨t, ht, lo⟩ := least_positive _ h₀
  obtain ⟨u,b,c,pos,eq,pt⟩ := ht
  have small : t ≤ C := by
    apply Nat.le_of_not_gt
    intro bad
    obtain ⟨d,e,_,_,good,lt,de⟩ := decrease (hc u) (by omega : C < b+c) pt
    have := lo (d+e) ⟨u,d,e,good,rfl,de⟩
    omega
  exact ⟨t, by omega, small, ⟨u,b,c,pos,eq,pt⟩,
    fun r i j pos hit => lo _ ⟨r,i,j,pos,rfl,hit⟩⟩

theorem bound (hp : 0 < C) (hc : ∀ r, Compressible G (A r) C)
    (hr : LocallyReachable G A) : IsReachableIn G A C := by
  refine ⟨hp, ?_⟩
  intro s
  obtain ⟨t, _, le, ⟨r,i,j,pos,eq,w⟩, _⟩ := first_hit hc hr s
  exact ⟨r, ⟨i, by omega⟩, ⟨j, by omega⟩, pos, by change i+j ≤ C; omega, w⟩

/-- Uniform Parikh displacement.  For the graph application, P=p+q is
    the common period, a controls transient walks, h the number of blocks.
    Neither p nor q individually needs to be positive. -/
structure Uniform (G : Graph n) (U : InputSupport n) (a h p q : Nat) : Prop where
  blocks : 0 < h
  period : 0 < p+q
  cut : ∀ i j v, a+h*(p+q) < i+j → InputWalk G U i j v →
    ∃ b c, i = b+p ∧ j = c+q ∧ InputWalk G U b c v
  pump : ∀ b c v, a < b+c → InputWalk G U b c v → InputWalk G U (b+p) (c+q) v

theorem Uniform.compressible (H : Uniform G U a h p q) :
    Compressible G U (a+h*(p+q)) := by
  intro i j s big pt
  obtain ⟨b,c,hi,hj,w⟩ := H.cut i j s big (inputPoint_iff.mp pt).1
  have hp := H.period
  have le : p+q ≤ h*(p+q) := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (p+q) H.blocks
  have long : a < b+c := by omega
  refine ⟨b,c,by omega,by omega,by omega,by omega,w,?_⟩
  intro v e
  rw [hi,hj]
  exact H.pump b c v long e

theorem uniform_bound (hh : 0 < h) (hp : 0 < p+q)
    (H : ∀ r, Uniform G (A r) a h p q) (hr : LocallyReachable G A) :
    IsReachableIn G A (a+h*(p+q)) :=
  bound (Nat.add_pos_right a (Nat.mul_pos hh hp)) (fun r => (H r).compressible) hr

end Surgery
end ILR
