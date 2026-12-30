import ILR.Bounds.Regroup

namespace ILR.Joint.Spectrum
open Free Bridge
variable {a b c d i j k l n m x y r s t p q Y : Nat} {A B : Row} {L : List Nat}

open Classical

def Hit (n Y : Nat) (L : List Nat) (p : Nat) :=
  n<p ∧ Prime p ∧ ∃ d∈L, d≤Y ∧ p∣d

/-- Only distinct large primes dividing at least one small determinant. -/
noncomputable def hits (n Y : Nat) (L : List Nat) :=
  (List.range (Y+1)).filter (fun p => decide (Hit n Y L p))

theorem valid_hit (h : p∈hits n Y L) : Hit n Y L p ∧ p≤Y := by
  obtain ⟨e,g⟩ := List.mem_filter.mp h
  exact ⟨of_decide_eq_true g,Nat.le_of_lt_succ (List.mem_range.mp e)⟩

theorem record (h : Hit n Y L p) (l : ∀ d∈L, 0<d) : p∈hits n Y L := by
  obtain ⟨d,g,z,a⟩ := h.2.2
  have := Nat.le_of_dvd (l _ g) a
  exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),decide_eq_true h⟩

theorem filtered (f : Nat → Bool) (h : L.Nodup) : (L.filter f).Nodup := by
  induction L with
  | nil => simp
  | cons p L ih =>
    obtain ⟨z,g⟩ := List.nodup_cons.mp h
    rw [List.filter_cons]
    split
    · exact List.nodup_cons.mpr ⟨fun e => z (List.mem_filter.mp e).1,ih g⟩
    exact ih g

theorem range_vol (n Y : Nat) (L : List Nat) :
    n^(hits n Y L).length ≤ volume (hits n Y L) ∧ volume (hits n Y L) ≤ Y^(hits n Y L).length :=
  sizes (fun _ g => ⟨Nat.le_of_lt (valid_hit g).1.1,(valid_hit g).2⟩)

theorem supports (w : Side x y A B) (g : Across A B m) :
    ∀ p∈allDets A B, p∣m := by
  intro _ e
  obtain ⟨⟨a,b⟩,ha,q⟩ := List.mem_flatMap.mp e
  obtain ⟨⟨c,d⟩,hb,rfl⟩ := List.mem_map.mp q
  have f : 0<det a b c d := cut_increasing (strict_length (w.1 _ ha)).1
    (strict_length (w.2 _ hb)).2 (w.1 _ ha) (w.2 _ hb)
  apply Int.ofNat_dvd.mp
  dsimp only
  rw [Int.toNat_of_nonneg (Int.le_of_lt f)]
  exact g _ _ _ _ ha hb

theorem hit_bound (Y : Nat) (w : Side x y A B) (sz : mass A + mass B ≤ n) :
    volume (hits n Y (allDets A B)) ≤ cutValue n := by
  obtain ⟨P,u,v,z⟩ := (cut_spec n).1 _ _ _ _ sz w
  apply Nat.le_trans _ v
  apply Nat.le_of_dvd u
  apply all_divide (filtered _ List.nodup_range) (fun _ e => (valid_hit e).1.2.1)
  intro p e
  obtain ⟨d,h,_,a⟩ := (valid_hit e).1.2.2
  exact Nat.dvd_trans a (supports w z _ h)

def Limit (n Y K : Nat) :=
  ∀ (x y : Nat) (A B : Row), mass A+mass B≤n → Side x y A B →
     (hits n Y (allDets A B)).length ≤ K

theorem small_limit (n Y : Nat) : Limit n Y (Y+1) := by
  intro _ _ _ _ _ _
  unfold hits
  exact Nat.le_trans (List.length_filter_le _ _) (by simp)

noncomputable def count (n Y : Nat) :=
  Classical.choose (least_exists _ (small_limit n Y))

theorem count_spec (n Y : Nat) : Limit n Y (count n Y) ∧
    ∀ K, Limit n Y K → count n Y≤K :=
  Classical.choose_spec (least_exists _ (small_limit n Y))

theorem count_attained (n Y : Nat) :
    ∃ x y A B, mass A+mass B≤n ∧ Side x y A B ∧
      (hits n Y (allDets A B)).length = count n Y := by
  by_cases e : count n Y=0
  · refine ⟨0,0,[],[],by simp [mass],by simp [Side],?_⟩
    have := (count_spec n Y).1 0 0 [] [] (by simp [mass]) (by simp [Side])
    omega
  apply Classical.byContradiction
  intro f
  have l : Limit n Y (count n Y-1) := by
    intro x y A B sz s
    have ne : (hits n Y (allDets A B)).length ≠ count n Y := fun h => f ⟨x,y,A,B,sz,s,h⟩
    have := (count_spec n Y).1 _ _ _ _ sz s
    omega
  have := (count_spec n Y).2 _ l;omega

theorem lower_count (n Y : Nat) : n^(count n Y) ≤ cutValue n := by
  obtain ⟨x,y,A,B,sz,s,e⟩ := count_attained n Y
  rw [← e]
  exact Nat.le_trans (range_vol n Y _).1 (hit_bound Y s sz)

end ILR.Joint.Spectrum
