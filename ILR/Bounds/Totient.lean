import ILR.Bounds.Fiber

namespace ILR.Joint.Residue
open Free Bridge Spectrum
variable {a b c d i j k l n m x y r s t p q Y : Nat} {A B : Row} {L : List Nat}

def countGcd (b x y : Nat) (L : List Nat) :=
  (L.filter (fun u => decide (x < u.gcd b ∧ u.gcd b ≤ y))).length

def band (b x y : Nat) := countGcd b x y (List.range b)

theorem split_countGcd (l : x≤k) (g : k≤y) (L : List Nat) :
    countGcd b x y L = countGcd b x k L + countGcd b k y L := by
  induction L with
  | nil => simp [countGcd]
  | cons u L ih =>
    unfold countGcd at *
    simp at ih
    by_cases h : u.gcd b ≤ x
    · simp [ih,Nat.not_lt.mpr h,Nat.not_lt.mpr (Nat.le_trans h l)]
    by_cases t : u.gcd b ≤ k
    · simp [ih, Nat.lt_of_not_ge h,t,Nat.le_trans t g,Nat.not_lt.mpr t,Nat.add_assoc,
        Nat.add_right_comm] <;> omega
    by_cases v : u.gcd b ≤ y
    · simp [ih,Nat.lt_of_not_ge h,Nat.lt_of_not_ge t,t,v,Nat.add_assoc]
    simp [ih,t,v]

theorem band_split (l : x≤k) (g : k≤y) :
    band b x y = band b x k + band b k y := split_countGcd l g _

theorem band_one (b k : Nat) : band b k (k+1) = (fiber b (k+1)).length := by
  have e : (fun u : Nat => decide (k<u.gcd b ∧ u.gcd b≤k+1)) =
      (fun u : Nat => decide (u.gcd b=k+1)) := by
    funext u
    have h : (k<u.gcd b ∧ u.gcd b≤k+1) ↔ u.gcd b=k+1 := by omega
    simp only [h]
  unfold band countGcd fiber
  rw [e]

theorem band_size (b x y : Nat) : band b x y ≤ b := by
  unfold band countGcd
  exact Nat.le_trans (List.length_filter_le _ _) (by simp)

theorem band_cover (hb : 0<b) (h : ∀ k, 0<k → k≤Y → k∣b) (g : x+l≤Y) :
    l*phi b ≤ Y*band b x (x+l) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [← Nat.add_assoc] at g ⊢
    rw [band_split (show x≤x+l by omega) (Nat.le_succ _),band_one,Nat.mul_add,Nat.succ_mul]
    exact Nat.add_le_add (ih (by omega)) (Nat.le_trans
      (charge hb (h _ (by omega) g)) (Nat.mul_le_mul_right _ g))

theorem dyadic (hb : 0<b) (h : ∀ k, 0<k → k≤2^j → k∣b) :
    j*phi b ≤ 2*band b 1 (2^j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hp : 0<2^j := Nat.pow_pos (by decide)
    rw [Nat.pow_succ,Nat.mul_two] at h ⊢
    have u := band_cover (x:=2^j) (l:=2^j) hb h (Nat.le_refl _)
    rw [Nat.add_mul] at u
    have v : 2^j*phi b ≤ 2^j*(2*band b (2^j) (2^j+2^j)) := by
      rw [Nat.two_mul,Nat.mul_add];exact u
    rw [Nat.succ_mul,band_split (show 1≤2^j by omega) (by omega),Nat.mul_add]
    exact Nat.add_le_add (ih (fun _ e f => h _ e (by omega)))
      (Nat.le_of_mul_le_mul_left v hp)

/-- Elementary harmonic saving without Euler products or asymptotics. -/
theorem totient (hb : 0<b) (h : period (2^j) ∣ b) : j*phi b ≤ 2*b :=
  Nat.le_trans (dyadic hb (fun _ e f => Nat.dvd_trans (period_dvd e f) h))
    (Nat.mul_le_mul_left 2 (band_size _ _ _))

end ILR.Joint.Residue
