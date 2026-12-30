import ILR.Bounds.OrbitCost

namespace ILR.Joint.Direct
open Free
open Bridge (lcmList list_spec list_pos Fee Tiny absolute present square cube cubeRoot cube_spec
  heavy_light big_cost reduce_row absolute_bound overhead_power)
open Spectrum (Prime)
variable {a b c d i j k l n m x y r s t p q z Y K H0 : Nat} {A B C D' E : Row}
  {f : Nat × Nat → Nat × Nat → Nat}

def bill (f : Nat × Nat → Nat × Nat → Nat) (A B : Row) :=
  lcmList (A.flatMap fun u => B.map (f u))

theorem bill_dvd : bill f A B∣K ↔ ∀ u∈A, ∀ v∈B, f u v∣K := by
  rw [bill,list_spec]
  constructor
  · intro h u a v b
    exact h _ (List.mem_flatMap.mpr ⟨u,a,List.mem_map.mpr ⟨v,b,rfl⟩⟩)
  intro h q m
  obtain ⟨u,a,t⟩ := List.mem_flatMap.mp m
  obtain ⟨v,b,rfl⟩ := List.mem_map.mp t
  exact h _ a _ b

theorem minimum (u : Fee f A B K) : 0<bill f A B ∧ bill f A B≤K := by
  obtain ⟨P,p,b,t⟩ := u
  have h := bill_dvd.mpr t
  exact ⟨Nat.pos_of_dvd_of_pos h p,Nat.le_trans (Nat.le_of_dvd p h) b⟩

theorem div_bill (w : C⊆A) : bill f C B ∣ bill f A B :=
  bill_dvd.mpr (fun _ m => bill_dvd.mp (Nat.dvd_refl (bill f A B)) _ (w m))

theorem submodular (p : 0<bill f A B) (pa : C⊆A) (pb : D'⊆A)
    (c : A⊆C++D') (e : E⊆C) (w : E⊆D') :
    bill f E B * bill f A B ≤ bill f C B * bill f D' B := by
  have left := Nat.pos_of_dvd_of_pos (div_bill pa) p
  have right := Nat.pos_of_dvd_of_pos (div_bill pb) p
  have small := Nat.dvd_gcd (div_bill (f:=f) (B:=B) e) (div_bill w)
  have big : bill f A B ∣ Nat.lcm (bill f C B) (bill f D' B) := by
    apply bill_dvd.mpr
    intro u h v y
    rcases List.mem_append.mp (c h) with g|g
    · exact Nat.dvd_trans (bill_dvd.mp (Nat.dvd_refl _) _ g _ y) (Nat.dvd_lcm_left _ _)
    exact Nat.dvd_trans (bill_dvd.mp (Nat.dvd_refl _) _ g _ y) (Nat.dvd_lcm_right _ _)
  apply Nat.le_of_dvd (Nat.mul_pos left right)
  rw [←Nat.gcd_mul_lcm (bill f C B) (bill f D' B)]
  exact Nat.mul_dvd_mul small big

theorem size_join (C D : Row) : mass (C++D)=mass C+mass D := by
  induction C with
  | nil => simp [mass]
  | cons a C ih => simp [mass,Nat.add_assoc] at ih ⊢;exact ih

theorem blend (a : C⊆A) (b : D'⊆A) : C++D'⊆A := by
  intro i z
  exact (List.mem_append.mp z).elim (fun h => a h) (fun h => b h)

/-- Delete r+1 disjoint blocks one at a time on the same side.
    Agreements of prime valuations are handled by gcd/lcm; no weighting,
    sorting or prime assignment is needed. -/
theorem keep (p : 0<bill f A B) (tiny : Tiny A q)
    (pay : ∀ Z, Z⊆A → mass Z+q ≤ mass A → Fee f Z B K)
    (ca : C⊆A) (da : D'⊆A) (cover : A⊆C++D')
    (len : mass C+mass D'=mass A) (big : (r+1)*(2*q)≤mass D') :
    bill f C B * (bill f A B)^r ≤ K^(r+1) := by
  induction r generalizing C D' with
  | zero =>
    simp only [Nat.pow_zero,Nat.mul_one,Nat.zero_add,Nat.pow_one]
    rw [Nat.one_mul] at big
    exact (minimum (pay _ ca (by omega))).2
  | succ r ih =>
    rw [Nat.succ_mul] at big
    have z : Tiny D' q := fun _ e => tiny _ (da e)
    obtain ⟨U,V,ud,vd,g,low,hi,e⟩ := Bridge.split_piece z
      (by have := Nat.le_mul_of_pos_left (2*q) (Nat.succ_pos r);omega)
    have ua : U⊆A := fun _ e => da (ud e)
    have va : V⊆A := fun _ e => da (vd e)
    have z1 : A⊆(C++U)++V := by
      intro i h
      rw [List.append_assoc]
      rcases List.mem_append.mp (cover h) with y|y
      · exact List.mem_append_left _ y
      exact List.mem_append_right _ (g y)
    have z2 : A⊆(C++U)++(C++V) := by
      intro i h
      rcases List.mem_append.mp (z1 h) with y|y
      · exact List.mem_append_left _ y
      exact List.mem_append_right _ (List.mem_append_right _ y)
    have w := ih (blend ca ua) va z1 (by rw [size_join];omega) (by omega)
    have u := (minimum (pay _ (blend ca va) (by rw [size_join];omega))).2
    have v := submodular p (blend ca ua) (blend ca va) z2
      (show C⊆C++U from fun _ h => List.mem_append_left _ h)
      (show C⊆C++V from fun _ h => List.mem_append_left _ h)
    calc
      _ = (bill f C B * bill f A B) * bill f A B ^ r := by
        rw [Nat.pow_succ,Nat.mul_comm _ (bill f A B),Nat.mul_assoc]
      _ ≤ (bill f (C++U) B * bill f (C++V) B) * bill f A B ^ r := Nat.mul_le_mul_right _ v
      _ = (bill f (C++U) B * bill f A B ^ r) * bill f (C++V) B := Nat.mul_right_comm _ _ _
      _ ≤ K^(r+1)*K := Nat.mul_le_mul w u
      _ = _ := (Nat.pow_succ K (r+1)).symm

theorem retain (p : 0<bill f A B) (tiny : Tiny A q)
    (pay : ∀ Z, Z⊆A → mass Z+q ≤ mass A → Fee f Z B K)
    (big : (r+1)*(2*q)≤mass A) : (bill f A B)^r ≤ K^(r+1) := by
  simpa [bill,lcmList] using keep (C:=[]) p tiny pay (by simp) (fun _ h => h)
    (by simp) (by simp [mass]) big


theorem bill_flip (f : Nat × Nat → Nat × Nat → Nat) (A B : Row) :
    bill f A B=bill (fun v u => f u v) B A := by
  apply Nat.dvd_antisymm
  · apply bill_dvd.mpr
    intro u x v y
    exact bill_dvd.mp (Nat.dvd_refl _) v y u x
  apply bill_dvd.mpr
  intro v y u x
  exact bill_dvd.mp (Nat.dvd_refl _) u x v y

/-- Reserve q units of budget at a cost of only a factor (r+1)/r
    in logarithms. It is enough that either row contains enough chunks. -/
theorem leverage (p : 0<bill f A B) (hk : 0<K) (ta : Tiny A q) (tb : Tiny B q)
    (sz : mass A+mass B≤n) (safe : 2*((r+1)*(2*q))+q≤n)
    (pay : ∀ C D, C⊆A → D⊆B → mass C+mass D+q≤n → Fee f C D K) :
    bill f A B ^ r ≤ K^(r+1) := by
  by_cases has : mass A+mass B+q≤n
  · have low := (minimum (pay A B (fun _ h => h) (fun _ h => h) has)).2
    exact Nat.le_trans (Nat.pow_le_pow_left low r) (Nat.pow_le_pow_right hk (Nat.le_succ _))
  by_cases huge : (r+1)*(2*q)≤mass A
  · exact retain p ta (fun Z g w => pay Z B g (fun _ h => h) (by omega)) huge
  rw [bill_flip] at p ⊢
  exact retain p tb (fun Z g w => (pay A Z (fun _ h => h) g (by omega)).flip) (by omega)

end ILR.Joint.Direct
