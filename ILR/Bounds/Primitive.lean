import ILR.Bounds.Normalize
namespace ILR.Joint.Spectrum
open Free Bridge
variable {a b c d i j k l n m x y r s t p q Y : Nat} {A B : Row} {L : List Nat}

theorem normalized_hit (sz : mass A + mass B ≤ n) (side : Side x y A B)
    (hit : p ∈ hits n Y (allDets A B)) :
    p ∈ hits n Y (allDets (A.map normalize) (B.map normalize)) := by
  obtain ⟨h,pr,d,mem,f,z⟩ := (valid_hit hit).1
  obtain ⟨u,a,w⟩ := List.mem_flatMap.mp mem
  obtain ⟨v,b,rfl⟩ := List.mem_map.mp w
  have l := (strict_length (side.1 _ a)).1
  have r := (strict_length (side.2 _ b)).2
  have b1 : u.1+u.2 ≤ mass A := mass_ge a
  have b2 : v.1+v.2 ≤ mass B := mass_ge b
  have s : 0<wedge u v := cut_increasing l r (side.1 _ a) (side.2 _ b)
  change (wedge u v).toNat ≤ Y at f
  change p ∣ (wedge u v).toNat at z
  rw [wedge_cost s] at f z
  obtain ⟨lu,su⟩ := bounds (u:=u) l
  obtain ⟨lv,sv⟩ := bounds (u:=v) r
  have pu : ¬p∣divisor u := by intro e;have := Nat.le_of_dvd lu e;omega
  have pv : ¬p∣divisor v := by intro e;have := Nat.le_of_dvd lv e;omega
  have cost := Nat.le_trans (Nat.le_mul_of_pos_left _ lv) (Nat.le_trans (Nat.le_mul_of_pos_left _ lu) f)
  exact record ⟨h,pr,(wedge (normalize u) (normalize v)).toNat,
    List.mem_flatMap.mpr ⟨normalize u,List.mem_map.mpr ⟨u,a,rfl⟩,
      List.mem_map.mpr ⟨normalize v,List.mem_map.mpr ⟨v,b,rfl⟩,rfl⟩⟩,
      cost,strip pr pv (strip pr pu z)⟩ (det_positive (normalize_side side))

theorem len_sub {S : List Nat} (h : L.Nodup) (sub : L ⊆ S) : L.length ≤ S.length := by
  induction L generalizing S with
  | nil => simp
  | cons t L ih =>
    obtain ⟨notin,nd⟩ := List.nodup_cons.mp h
    have : L ⊆ S.erase t := by
      intro w hw
      have ne : w≠t := by intro e; subst w; contradiction
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem _ hw))
    have s := ih nd this
    have mem := sub (List.mem_cons_self)
    have := List.length_pos_of_mem mem
    rw [List.length_erase_of_mem mem] at s
    rw [List.length_cons]
    omega

/-- The same count is attained on a pair of rows of primitive directions.
    Normalization may cause a previously too large determinant to enter the window. -/
theorem primitive_max (n Y : Nat) :
    ∃ x y A B, mass A+mass B≤n ∧ Side x y A B ∧
      (hits n Y (allDets A B)).length = count n Y ∧
      (∀ u∈A, divisor u=1) ∧ (∀ v∈B, divisor v=1) := by
  obtain ⟨x,y,A,B,sz,s,e⟩ := count_attained n Y
  have cost := Nat.le_trans (Nat.add_le_add (normalize_mass A) (normalize_mass B)) sz
  have side := normalize_side s
  refine ⟨x,y,_,_,cost,side,Nat.le_antisymm ((count_spec n Y).1 _ _ _ _ cost side) ?_,?_,?_⟩
  · rw [←e]
    exact len_sub (filtered _ List.nodup_range) (fun _ g => normalized_hit sz s g)
  · intro _ h
    obtain ⟨u,f,rfl⟩ := List.mem_map.mp h
    exact primitive (strict_length (s.1 _ f)).1
  intro _ h
  obtain ⟨v,f,rfl⟩ := List.mem_map.mp h
  exact primitive (strict_length (s.2 _ f)).2

end ILR.Joint.Spectrum
