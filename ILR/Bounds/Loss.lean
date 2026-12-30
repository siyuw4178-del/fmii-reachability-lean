import ILR.Bounds.Clock

namespace ILR.Joint.Bridge
open Free
variable {a b c d i j k l n m x y r s : Nat} {A B : Row}

/-- All pair charges divide their determinants. -/
theorem charge_upper : charge a b c d x y ∣ (det a b c d).natAbs := by
  unfold charge pay
  exact ⟨_,(Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm.trans (Nat.mul_comm _ _)⟩

theorem clock_upper (sz : mass A+mass B ≤ n) (z : Side x y A B) :
    clock A B x y ≤ cutValue n := by
  obtain ⟨P,p,le,ac⟩ := (cut_spec n).1 x y A B sz z
  apply Nat.le_trans _ le
  apply Nat.le_of_dvd p
  rw [clock_test]
  rintro ⟨a,b⟩ hu ⟨c,d⟩ hv
  have m := Int.natAbs_dvd_natAbs.mpr (ac a b c d hu hv)
  simpa using Nat.dvd_trans (charge_upper (x:=x) (y:=y)) m

theorem charge_lower :
    (det a b c d).natAbs ∣ charge a b c d x y * (det a b x y).natAbs := by
  let u := (det a b c d).natAbs
  let v := (det x y c d).natAbs
  let w := (det a b x y).natAbs
  have l : u.gcd (v.gcd w) ∣ w :=
    Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
  have h := Nat.mul_dvd_mul_left (pay u v w) l
  rw [Nat.mul_comm (pay u v w),show u.gcd (v.gcd w)*pay u v w=u from
    Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)] at h
  exact h

theorem clock_lower (M : Nat) (pay : ∀ p∈A, (det p.1 p.2 x y).natAbs ∣ M) :
    Across A B (clock A B x y * M) := by
  intro a b c d ha hb
  have mul := Nat.mul_dvd_mul
    ((clock_test A B x y _).mp (Nat.dvd_refl _) _ ha _ hb) (pay _ ha)
  apply Int.natAbs_dvd_natAbs.mp
  change (det a b c d).natAbs ∣ clock A B x y * M
  exact Nat.dvd_trans (charge_lower (x:=x) (y:=y)) mul

theorem box_count (k : Nat) : (box k).length=(k+1)*(k+1) := by
  suffices ∀ L : List Nat, (cart L k).length=L.length*(k+1) by
    simpa [box] using this (List.range (k+1))
  intro L
  induction L with
  | nil => simp [cart]
  | cons p L ih =>
    unfold cart at ih ⊢
    rw [List.flatMap_cons,List.length_append,List.length_map,List.length_range,ih,
      List.length_cons,Nat.succ_mul,Nat.add_comm]

def largeRow (A : Row) (k : Nat) := A.filter (fun p => decide (k<p.1+p.2))

theorem count_large (k : Nat) (A : Row) : (largeRow A k).length*(k+1) ≤ mass A := by
  induction A with
  | nil => simp [largeRow,mass]
  | cons p A ih =>
    have eq : mass (p::A)=p.1+p.2+mass A := by simp [mass]
    unfold largeRow at ih ⊢
    rw [eq,List.filter_cons]
    split
    · rename_i e
      simp only [decide_eq_true_eq] at e
      rw [List.length_cons,Nat.succ_mul]
      omega
    omega

theorem reduce_row (k : Nat) (sz : mass A≤n) :
    ∃ C : Row, A ⊆ C ∧ C ⊆ A ∧ C.length≤(k+1)*(k+1)+n/(k+1) := by
  let F := (box k).filter (fun p => A.contains p)
  have f := List.length_filter_le (fun p => A.contains p) (box k)
  rw [box_count] at f
  have b := (Nat.le_div_iff_mul_le (Nat.succ_pos k)).mpr
    (Nat.le_trans (count_large k A) sz)
  refine ⟨F++largeRow A k,?_,?_,?_⟩
  · rintro ⟨a,b⟩ e
    apply List.mem_append.mpr
    by_cases z : a+b≤k
    · exact .inl (List.mem_filter.mpr ⟨mem_box z,by simpa using e⟩)
    exact .inr (List.mem_filter.mpr ⟨e,by simp;omega⟩)
  · intro p e
    rcases List.mem_append.mp e with e|e
    · simpa using (List.mem_filter.mp e).2
    exact (List.mem_filter.mp e).1
  rw [List.length_append];exact Nat.add_le_add f b

theorem row_payment (C : Row) (f : Nat × Nat → Nat)
    (sz : ∀ p∈C, 0<f p ∧ f p≤n*n) :
    ∃ M, 0<M ∧ M≤(n*n)^C.length ∧ ∀ p∈C, f p∣M := by
  induction C with
  | nil => exact ⟨1,by decide,by simp,by simp⟩
  | cons p C ih =>
    obtain ⟨M,pos,le,cm⟩ := ih (fun q y => sz q (List.mem_cons_of_mem _ y))
    obtain ⟨h,g⟩ := sz _ List.mem_cons_self
    refine ⟨M*f p,Nat.mul_pos pos h,?_,?_⟩
    · rw [List.length_cons,Nat.pow_succ]
      exact Nat.mul_le_mul le g
    intro q mem
    rcases List.mem_cons.mp mem with rfl|z
    · exact Nat.dvd_mul_left _ _
    exact Nat.dvd_trans (cm _ z) (Nat.dvd_mul_right _ _)

def overhead (n k : Nat) := (n*n)^((k+1)*(k+1)+n/(k+1))

theorem recover_clock (hn : 0<n) (k : Nat) (sz : mass A+mass B≤n)
    (dir : x+y ≤ n) (z : Side x y A B) :
    ∃ M, 0<M ∧ M≤overhead n k ∧ Across A B (clock A B x y*M) := by
  obtain ⟨C,ac,ca,le⟩ := reduce_row k (A:=A) (n:=n) (by omega)
  have g : ∀ p∈C, 0<(det p.1 p.2 x y).natAbs ∧ (det p.1 p.2 x y).natAbs≤n*n := by
    rintro ⟨a,b⟩ h
    have l := mass_ge (ca h)
    have cost := Nat.mul_le_mul (show a≤n by omega) (show y≤n by omega)
    have pos := z.1 _ (ca h)
    simp only [det,← Int.ofNat_mul] at pos ⊢
    omega
  obtain ⟨M,pos,s,md⟩ := row_payment C _ g
  exact ⟨M,pos,Nat.le_trans s (Nat.pow_le_pow_right (Nat.mul_pos hn hn) le),
    clock_lower M (fun p e => md p (ac e))⟩

end ILR.Joint.Bridge
