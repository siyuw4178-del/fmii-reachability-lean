import ILR.Bounds.EdgePacking

namespace ILR.Joint.Free
variable {n t P D x y i j a b c d e f g h r s K : Nat}
  {G : Graph n} {u v w z : Fin n} {S L : List (Fin n)}
  {M : List Nat}

/-- A sum-bounded list has a small common multiple:
    elementary upper bound on the Landau function. -/
theorem edge_blocks (k : Nat) (l : M.sum ≤ n) (small : ∀ p∈M, 0<p) :
    ∃ N j : Nat, 0<N ∧ j*(k+1) ≤ M.sum ∧ N≤n^j ∧ ∀ p∈M, p ∣ N*period k := by
  induction M with
  | nil => exact ⟨1,0,by decide,by simp,by simp,by simp⟩
  | cons p M ih =>
    rw [List.sum_cons] at l ⊢
    obtain ⟨N,j,h,tot,sz,pay⟩ := ih (by omega) (fun a b => small a (List.mem_cons_of_mem _ b))
    have g := small p List.mem_cons_self
    by_cases s : p≤k
    · refine ⟨N,j,h,by omega,sz,?_⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact Nat.dvd_trans (period_dvd g s) (Nat.dvd_mul_left _ _)
      exact pay _ hq
    · refine ⟨N*p,j+1,Nat.mul_pos h g,?_,?_,?_⟩
      · rw [Nat.succ_mul]; omega
      · rw [Nat.pow_succ]
        exact Nat.mul_le_mul sz (by omega)
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_mul_right _ _)
        rw [Nat.mul_right_comm]
        exact Nat.dvd_trans (pay _ hq) (Nat.dvd_mul_right _ _)

def edgeCost (n k : Nat) := n^(n/(k+1))*period k

def LandauEnvelope (n K : Nat) :=
  ∀ M : List Nat, M.sum ≤ n → (∀ p∈M, 0<p) →
    ∃ N : Nat, 0<N ∧ N≤K ∧ ∀ p∈M, p ∣ N

theorem charge_edge (hn : 0<n) (k : Nat) : LandauEnvelope n (edgeCost n k) := by
  intro M l small
  obtain ⟨N,j,h,tot,sz,pay⟩ := edge_blocks k l small
  have exp := (Nat.le_div_iff_mul_le (show 0<k+1 by omega)).mpr (Nat.le_trans tot l)
  have cost := Nat.le_trans sz (Nat.pow_le_pow_right hn exp)
  exact ⟨_,Nat.mul_pos h (period_pos _),Nat.mul_le_mul_right _ cost,pay⟩

theorem landau_trivial (n : Nat) : LandauEnvelope n (period n) := by
  intro M l small
  obtain ⟨N,j,h,tot,sz,pay⟩ := edge_blocks n l small
  have : j=0 := by
    by_cases z : j=0
    · exact z
    have := Nat.mul_le_mul_right (n+1) (show 1≤j by omega)
    rw [Nat.one_mul] at this;omega
  subst j
  simp only [Nat.pow_zero] at sz
  rw [show N=1 by omega,Nat.one_mul] at pay
  exact ⟨_,period_pos _,Nat.le_refl _,pay⟩

noncomputable def landau (n : Nat) := Classical.choose (least_exists _ (landau_trivial n))

theorem landau_spec (n : Nat) :
    LandauEnvelope n (landau n) ∧ ∀ k, LandauEnvelope n k → landau n ≤ k :=
  Classical.choose_spec (least_exists _ (landau_trivial n))

theorem landau_upper (hn : 0<n) (k : Nat) : landau n ≤ edgeCost n k :=
  (landau_spec n).2 _ (charge_edge hn k)

end ILR.Joint.Free
