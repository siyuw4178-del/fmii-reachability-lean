import ILR.Bounds.VolumeLarge

namespace ILR.Joint.Fees
open Free Spectrum Volume
variable {a b c d i j k l n m x y r s t p q Y : Nat} {A B : Row}
  {L S U V : List Nat} {f : Nat → Nat}

theorem perm_sum (h : L.Perm S) : L.sum=S.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp;omega
  | trans _ _ f g => exact f.trans g

theorem split_fee (f : Nat → Nat) (m : d∈S) :
    (S.map f).sum=f d+((S.erase d).map f).sum :=
  perm_sum ((List.perm_cons_erase m).map f)

def asc (L : List Nat) := L.mergeSort (fun x y => decide (x≤y))
def smallest (r : Nat) (L : List Nat) := ((asc L).take r).sum

theorem sorted (L : List Nat) : List.Pairwise (·≤·) (asc L) := by
  have h := List.sorted_mergeSort (le:=fun x y : Nat => decide (x≤y))
    (by intro;intro;intro;simp;omega) (by intro;intro;simp;omega) L
  simpa [asc] using h

theorem split_deficit (k : Nat) (L S : List Nat) :
    deficit k (L++S)=deficit k L + deficit k S := by
  unfold deficit
  rw [List.map_append]
  exact join_sum _ _

theorem deficit_low (h : ∀ x∈L, x≤k) : L.sum + deficit k L = k*L.length := by
  induction L with
  | nil => simp [deficit]
  | cons p L ih =>
    have := ih (fun _ e => h _ (List.mem_cons_of_mem _ e))
    have := h p List.mem_cons_self
    simp only [deficit,List.sum_cons,List.map_cons,List.length_cons,Nat.mul_succ] at *
    omega

theorem deficit_high (h : ∀ x∈L, k≤x) : deficit k L=0 := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    have := ih (fun _ e => h _ (List.mem_cons_of_mem _ e))
    have := h p List.mem_cons_self
    simp only [deficit,List.map_cons,List.sum_cons] at *
    omega

theorem separator (h : ∀ a∈U, ∀ b∈V, a≤b) :
    ∃ k, (∀ a∈U, a≤k) ∧ (∀ b∈V, k≤b) := by
  induction U with
  | nil => exact ⟨0,by simp,by simp⟩
  | cons p U ih =>
    obtain ⟨k,u,v⟩ := ih (fun _ e => h _ (List.mem_cons_of_mem _ e))
    refine ⟨max p k,?_,?_⟩
    · intro a e
      rcases List.mem_cons.mp e with rfl|g
      · exact Nat.le_max_left _ _
      exact Nat.le_trans (u _ g) (Nat.le_max_right _ _)
    exact fun _ e => Nat.max_le.mpr ⟨h p List.mem_cons_self _ e,v _ e⟩

/-- Parametric order-statistic formula, valid also at ties and r=0. -/
theorem threshold (h : r≤S.length) :
    ∃ k, smallest r S + deficit k S = k*r := by
  let U := (asc S).take r
  let V := (asc S).drop r
  have q : U++V=asc S := List.take_append_drop _ _
  have sortedUV : List.Pairwise (·≤·) (U++V) := q.symm ▸ sorted S
  obtain ⟨k,l,t⟩ := separator (List.pairwise_append.mp sortedUV).2.2
  refine ⟨k,?_⟩
  have e : (U++V).Perm S := by rw [q];exact List.mergeSort_perm _ _
  have g : deficit k (U++V)=deficit k S := perm_sum (e.map _)
  have z : U.length=r := by
    unfold U asc;rw [List.length_take,List.length_mergeSort,Nat.min_eq_left h]
  change U.sum+deficit k S=_
  rw [←g,split_deficit,deficit_high t,Nat.add_zero,deficit_low l,z]

end ILR.Joint.Fees
