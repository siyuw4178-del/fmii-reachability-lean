import ILR.Bounds.Equivalent

namespace ILR.Joint.Spectrum
open Free Bridge
variable {a b c d i j k l n m x y r s t p q Y : Nat} {A B : Row} {L : List Nat}

variable {u v : Nat × Nat}

def divisor (u : Nat × Nat) := u.1.gcd u.2
def normalize (u : Nat × Nat) := (u.1/divisor u,u.2/divisor u)
def wedge (u v : Nat × Nat) := det u.1 u.2 v.1 v.2

theorem bounds (h : 0<u.1+u.2) : 0<divisor u ∧ divisor u≤u.1+u.2 := by
  unfold divisor
  by_cases e : 0<u.1
  · exact ⟨Nat.pos_of_ne_zero (Nat.gcd_ne_zero_left (by omega)),
      Nat.le_trans (Nat.gcd_le_left _ e) (by omega)⟩
  exact ⟨Nat.pos_of_ne_zero (Nat.gcd_ne_zero_right (by omega)),
    Nat.le_trans (Nat.gcd_le_right _ (by omega)) (by omega)⟩

theorem primitive (h : 0<u.1+u.2) : divisor (normalize u) = 1 := by
  have := (bounds h).1
  simp only [normalize,divisor]
  rw [Nat.gcd_div (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)]
  exact Nat.div_self this

theorem normalize_mass (A : Row) : mass (A.map normalize) ≤ mass A := by
  induction A with
  | nil => simp
  | cons p A ih =>
    have h : mass (p::A)=p.1+p.2+mass A := by simp [mass]
    have g : mass (List.map normalize (p::A)) =
        (normalize p).1+(normalize p).2+mass (A.map normalize) := by simp [mass]
    rw [h,g]
    exact Nat.add_le_add (Nat.add_le_add (Nat.div_le_self _ _) (Nat.div_le_self _ _)) ih

theorem wedge_left (u v : Nat × Nat) :
    wedge u v = ↑(divisor u) * wedge (normalize u) v := by
  simp only [wedge,det,normalize,Int.mul_sub,← Int.mul_assoc]
  rw [← Int.ofNat_mul (divisor u),← Int.ofNat_mul (divisor u)]
  simp only [divisor,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
    Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]

theorem wedge_right (u v : Nat × Nat) :
    wedge u v = ↑(divisor v) * wedge u (normalize v) := by
  simp only [wedge,det,normalize,Int.mul_sub]
  rw [Int.mul_left_comm (↑(divisor v)) _ _,Int.mul_left_comm (↑(divisor v)) _ _,
    ← Int.ofNat_mul (divisor v),← Int.ofNat_mul (divisor v)]
  simp only [divisor,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
    Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]

theorem normalize_left (h : 0<wedge u v) : 0<wedge (normalize u) v := by
  rw [wedge_left] at h
  apply Int.lt_of_not_ge
  intro g
  have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.ofNat_nonneg (divisor u)) g
  omega

theorem normalize_right (h : 0<wedge u v) : 0<wedge u (normalize v) := by
  rw [wedge_right] at h
  apply Int.lt_of_not_ge
  intro g
  have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.ofNat_nonneg (divisor v)) g
  omega

theorem normalize_side (h : Side x y A B) :
    Side x y (A.map normalize) (B.map normalize) := by
  constructor
  · intro t e
    obtain ⟨u,g,rfl⟩ := List.mem_map.mp e
    exact normalize_left (v:=(x,y)) (h.1 _ g)
  intro t e
  obtain ⟨v,g,rfl⟩ := List.mem_map.mp e
  exact normalize_right (u:=(x,y)) (h.2 _ g)

theorem wedge_cost (h : 0<wedge u v) :
    (wedge u v).toNat = divisor u*(divisor v*(wedge (normalize u) (normalize v)).toNat) := by
  have l := normalize_right (normalize_left h)
  have g := wedge_left u v
  rw [wedge_right (normalize u) v] at g
  apply Int.ofNat_inj.mp
  rw [Int.toNat_of_nonneg (by omega),Int.ofNat_mul,Int.ofNat_mul,Int.toNat_of_nonneg (by omega)]
  exact g

end ILR.Joint.Spectrum
