import ILR.Bounds.Envelope

namespace ILR.Joint.Free
variable {n m t P D x y i j a b c d e f g h r s K : Nat}
  {G : Graph n} {u v w z : Fin n} {S L : List (Fin n)}
  {A B M : Row}

theorem mass_ge (h : (a,b) ∈ A) : a+b ≤ mass A := by
  induction A with
  | nil => simp at h
  | cons p A ih =>
    have eq : mass (p::A)=p.1+p.2+mass A := by simp [mass]
    rcases List.mem_cons.mp h with t|h
    · cases t; simp [eq]
    have := ih h
    omega

theorem strict_length (e : 0<det a b c d) : 0<a+b ∧ 0<c+d := by
  have f : ∀ a b : Nat, a+b=0 → a=0 ∧ b=0 := by intro;intro;omega
  by_cases z : a+b=0
  · obtain ⟨rfl,rfl⟩ := f _ _ z
    simp [det] at e
  by_cases z' : c+d=0
  · obtain ⟨rfl,rfl⟩ := f _ _ z'
    simp [det] at e
  omega

theorem crude (n : Nat) : CutEnvelope n (period (n*n)) := by
  intro x y A B cost cut
  refine ⟨_,period_pos _,Nat.le_refl _,?_⟩
  intro a b c d f g
  have l := cut.1 _ f
  have r := cut.2 _ g
  have p := cut_increasing (strict_length l).1 (strict_length r).2 l r
  have := mass_ge f
  have := mass_ge g
  exact det_dvd (by omega) (by omega) p

theorem least_exists {F : Nat → Prop} (n : Nat) (p : F n) :
    ∃ k, F k ∧ ∀ m, F m → k ≤ m := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases z : ∃ m, m < n ∧ F m
    · obtain ⟨m,l,h⟩ := z
      exact ih m l h
    exact ⟨n,p,fun m h => Nat.le_of_not_lt (fun e => z ⟨m,e,h⟩)⟩

/-- The least common bound on the per-array lcm; NOT its logarithm.
    This is purely arithmetic and independent of the graph. -/
noncomputable def cutValue (n : Nat) := Classical.choose (least_exists _ (crude n))

theorem cut_spec (n : Nat) :
    CutEnvelope n (cutValue n) ∧ ∀ k, CutEnvelope n k → cutValue n ≤ k :=
  Classical.choose_spec (least_exists _ (crude n))

theorem cut_value_le (n : Nat) : cutValue n ≤ period (n*n) :=
  (cut_spec n).2 _ (crude n)

noncomputable def graphLimit (n t k : Nat) := cap n t (total n t k (cutValue n))

theorem all_graphs (hn : 0<n) (ht : 0<t) (sc : SCCBound G t) (k : Nat)
    (U : Inputs n m) : LocallyReachable G U ↔ IsReachableIn G U (graphLimit n t k) :=
  cut_iff sc ht ((cut_spec n).1.budget hn k sc) U

theorem unconditional (hn : 0<n) (G : Graph n) (U : Inputs n m) (k : Nat) :
    LocallyReachable G U ↔ IsReachableIn G U (graphLimit n n k) :=
  all_graphs hn hn (all_scc G) k U

end ILR.Joint.Free
