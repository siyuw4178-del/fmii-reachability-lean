import ILR.Bounds.Gate

namespace ILR.Joint.Bridge
variable {a b c d i j k l n m x y r s : Nat}

def pay (D E F : Nat) := D / Nat.gcd D (Nat.gcd E F)

theorem pay_pos (h : 0<a) : 0<pay a b c := by
  apply Nat.div_pos (Nat.le_of_dvd h (Nat.gcd_dvd_left _ _))
  exact Nat.gcd_pos_of_pos_left _ h

theorem pay_spec (h : 0<a) :
    pay a b c ∣ k ↔ a∣b*k ∧ a∣c*k := by
  have hp := Nat.gcd_pos_of_pos_left (Nat.gcd b c) h
  have eq : a.gcd (b.gcd c)*pay a b c=a := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  constructor
  · intro z
    have dvd := Nat.mul_dvd_mul_left (a.gcd (b.gcd c)) z
    rw [eq,← Nat.gcd_mul_right,← Nat.gcd_mul_right] at dvd
    have e := Nat.dvd_trans dvd (Nat.gcd_dvd_right _ _)
    exact ⟨Nat.dvd_trans e (Nat.gcd_dvd_left _ _),Nat.dvd_trans e (Nat.gcd_dvd_right _ _)⟩
  · rintro ⟨f,g⟩
    apply Nat.dvd_of_mul_dvd_mul_left hp
    rw [eq,← Nat.gcd_mul_right,← Nat.gcd_mul_right]
    exact Nat.dvd_gcd (Nat.dvd_mul_right _ _) (Nat.dvd_gcd f g)

def charge (a b c d x y : Nat) :=
  pay (det a b c d).natAbs (det x y c d).natAbs (det a b x y).natAbs

theorem translated (x y k a b c d : Nat) :
    det (x*k) (y*k) c d=det x y c d*k ∧
    det a b (x*k) (y*k)=det a b x y*k := by
  simp only [det,Int.ofNat_mul,Int.sub_mul,Int.mul_sub,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  trivial

theorem pay_zero (h : 0<det a b c d) :
    congruent a b c d (x*k) (y*k) ↔ charge a b c d x y∣k := by
  obtain ⟨f,g⟩ := translated x y k a b c d
  have z : 0<(det a b c d).natAbs := Int.natAbs_pos.mpr (by omega)
  unfold charge congruent
  rw [pay_spec z,f,g,← Int.natAbs_dvd_natAbs,← Int.natAbs_dvd_natAbs (b:=det a b x y*k)]
  simp [Int.natAbs_mul]

theorem bridge_period (left : 0<det a b x y) (right : 0<det x y c d) (k : Nat) :
    competes a b c d (x*k) (y*k) ↔ ¬charge a b c d x y∣k := by
  have u := (Free.strict_length left).1
  have v := (Free.strict_length right).2
  have h := Free.cut_increasing u v left right
  obtain ⟨p,q⟩ := translated x y k a b c d
  have lo := Int.mul_nonneg (Int.le_of_lt left) (Int.ofNat_nonneg k)
  have hi := Int.mul_nonneg (Int.le_of_lt right) (Int.ofNat_nonneg k)
  rw [lower_gate u v (by omega) (by omega),pay_zero h]

end ILR.Joint.Bridge
