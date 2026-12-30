import ILR.Bounds.KinkBand

namespace ILR.Joint.Kink.Thin
open Free
open Bridge (lcmList list_spec list_pos Fee Tiny absolute present square cube cubeRoot cube_spec
  heavy_light big_cost reduce_row absolute_bound overhead_power row_payment count_large largeRow)
open Direct (heavyFee toll wages costH bits mulbits)
open Direct.Thin (dirt gateCount free_up borders line exposure)
variable {a b c d i j k l n m x y r s t p q z u v h K P : Nat} {A B C E : Row}

theorem x_pos (l : 0<det a b x y) : 0<a := by
  by_cases e : a=0
  · rw [det,e,←Int.ofNat_mul,←Int.ofNat_mul,Nat.zero_mul] at l;omega
  omega

theorem y_pos (l : 0<det x y c d) : 0<d := by
  by_cases e : d=0
  · rw [det,e,←Int.ofNat_mul,←Int.ofNat_mul,Nat.mul_zero] at l;omega
  omega

def unit (p : Nat × Nat) :=
  (p.1/p.1.gcd p.2,p.2/p.1.gcd p.2)

theorem normal (h : 0<a) :
    (unit (a,b)).1.gcd (unit (a,b)).2=1 ∧
    (unit (a,b)).1+(unit (a,b)).2≤a+b ∧
    ∀ c d, det a b c d=
      det (unit (a,b)).1 (unit (a,b)).2 c d*(↑(a.gcd b):Int) := by
  let g := a.gcd b
  have gp : 0<g := Nat.gcd_pos_of_pos_left b h
  have e : a/g*g=a := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have f : b/g*g=b := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  refine ⟨?_,Nat.add_le_add (Nat.div_le_self _ _) (Nat.div_le_self _ _),?_⟩
  · apply Nat.eq_of_mul_eq_mul_right gp
    change (a/g).gcd (b/g)*g=1*g
    rw [←Nat.gcd_mul_right,e,f,Nat.one_mul]
  intro c d
  change det a b c d=det (a/g) (b/g) c d*(g:Int)
  rw [←Direct.scaleL,e,f]

theorem normal_length (A : Row) : mass (A.map unit)≤mass A := by
  induction A with
  | nil => simp [mass]
  | cons u A ih =>
    simp only [mass,List.map_cons,List.sum_cons] at ih ⊢
    exact Nat.add_le_add (Nat.add_le_add (Nat.div_le_self _ _) (Nat.div_le_self _ _)) ih

theorem normal_side (f : Side x y A B) : Side x y (A.map unit) B := by
  refine ⟨?_,f.2⟩
  intro u h
  obtain ⟨⟨a,b⟩,m,rfl⟩ := List.mem_map.mp h
  have d : 0<det a b x y := f.1 _ m
  have e := (normal (b:=b) (x_pos d)).2.2 x y
  rw [e] at d
  apply Int.lt_of_mul_lt_mul_right _ (Int.ofNat_nonneg (a.gcd b))
  rwa [Int.zero_mul]

theorem selection (f : Side x y A B) :
    ∀ a b, (a,b)∈A.map unit → a.gcd b=1 := by
  intro a b h
  obtain ⟨⟨i,j⟩,m,e⟩ := List.mem_map.mp h
  have t := (normal (b:=j) (x_pos (a:=i) (b:=j) (f.1 _ m))).1
  rw [e] at t
  exact t

theorem axis (g : Nat × Nat → Nat) (sz : mass A≤n)
    (ok : ∀ p∈A, 0<g p ∧ g p ≤ p.1+p.2)
    (hn : 0<n) (hj : n<cube (j+1)) :
    ∃ M, 0<M ∧ M≤heavyFee n 0 j ∧ ∀ p∈A, g p ∣ M := by
  obtain ⟨C,ac,ca,c⟩ := reduce_row j sz
  obtain ⟨M,mp,b,u⟩ := row_payment (n:=n) C g (by
    rintro ⟨a,b⟩ t
    have f := ok _ (ca t)
    exact ⟨f.1,Nat.le_trans f.2 (Nat.le_trans (mass_ge (ca t))
      (Nat.le_trans sz (Nat.le_mul_of_pos_right n hn)))⟩)
  exact ⟨M,mp,Nat.le_trans b (Nat.le_trans (Nat.pow_le_pow_right (Nat.mul_pos hn hn) c)
    (overhead_power (Nat.le_refl _) hj)),fun p h => u _ (ac h)⟩

theorem toll_bound (F : Rig) (sz : F.W+F.M≤n) (hn : 0<n) (hj : n<cube (j+1)) :
    F.toll≤heavyFee n 0 j := by
  unfold Rig.W Rig.M at sz
  obtain ⟨M,p,v,d⟩ := wages (n:=n) F.side (by omega) (by omega) hn hj
  apply Nat.le_trans _ v
  apply Nat.le_of_dvd p
  apply (list_spec _ _).mpr
  intro u h
  obtain ⟨⟨a,b⟩,ha,rfl⟩ := List.mem_map.mp h
  have f : 0<det a b F.x F.y := F.side.1 _ ha
  change (det a b F.x F.y).toNat ∣ M
  rw [show (det a b F.x F.y).toNat=(det a b F.x F.y).natAbs by omega]
  exact d _ _ ha

end ILR.Joint.Kink.Thin
