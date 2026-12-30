import ILR.Bounds.CoverPrimes

namespace ILR.Joint.Residue
open Free Bridge Spectrum
variable {a b c d i j k l n m x y r s t p q Y : Nat} {A B : Row} {L : List Nat}

theorem array_floor (h : 40≤a) (ha : a≤b)
    (space : 2*(a*a)+2*(b*phi b) ≤ n) (pay : 4*t ≤ a*b) :
    2^t ≤ cutValue n := by
  have hb : 0<b := by omega
  obtain ⟨m,pm,bm,acc⟩ := (cut_spec n).1 _ _ _ _ (Nat.le_trans (budget a b) space)
    (array_side a b)
  have bs := Nat.mul_le_mul_right b h
  have u : 2^(t+9*b) ≤ period (a*b) := period_ge (by omega)
  have v := Nat.le_trans u (Nat.le_of_dvd (Nat.mul_pos pm (Nat.pow_pos (period_pos b)))
    (cover hb ha acc))
  have w := Nat.pow_le_pow_left (Binomial.period_le b) 3
  rw [←Nat.pow_mul,show 3*b*3=9*b by omega] at w
  have g := Nat.le_trans v (Nat.mul_le_mul bm w)
  rw [Nat.pow_add] at g
  exact Nat.le_of_mul_le_mul_right g (Nat.pow_pos (by decide))

/-- For q≥1 select b in [qa, 2qa] divisible by all integers through 2^(q²).
    Taking the next multiple rather than assuming perfect divisibility
    keeps the resulting lower bound valid for every large n. -/
theorem choose_multiple (hq : 0<q) (l : period (2^(q*q)) ≤ a) :
    ∃ b, q*a≤b ∧ b≤2*(q*a) ∧ q*q*phi b ≤ 2*b := by
  let z := period (2^(q*q))
  have p : 0<z := period_pos _
  let b := z*(q*a/z+1)
  have u : q*a≤b ∧ b≤2*(q*a) := by
    have g := Nat.mod_add_div (q*a) z
    have t := Nat.mod_lt (q*a) p
    have f : z ≤ q*a := Nat.le_trans l (Nat.le_mul_of_pos_left _ hq)
    unfold b
    rw [Nat.mul_succ];omega
  exact ⟨b,u.1,u.2,totient (Nat.mul_pos p (Nat.succ_pos _)) (Nat.dvd_mul_right _ _)⟩

theorem choose_space (hq : 0<q) (e : b≤2*(q*a)) (h : q*q*phi b≤2*b) :
    2*(a*a)+2*(b*phi b) ≤ 18*(a*a) := by
  have l := Nat.mul_le_mul_left b h
  rw [Nat.mul_left_comm b (q*q), Nat.mul_left_comm b 2] at l
  have f := Nat.mul_le_mul e e
  rw [Nat.mul_mul_mul_comm 2, Nat.mul_mul_mul_comm q] at f
  have z := Nat.le_trans l (Nat.mul_le_mul_left 2 f)
  have w : b * phi b ≤ 8*(a*a) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hq hq)
    rw [Nat.mul_left_comm (q*q) 8]
    omega
  omega

theorem saving (hq : 0<q) (h : 40≤a)
    (l : period (2^(q*q)) ≤ a) (space : 18*(a*a) ≤ n) (pay : 4*t ≤ q*(a*a)) :
    2^t ≤ cutValue n := by
  obtain ⟨b,lo,hi,u⟩ := choose_multiple hq l
  have g := Nat.le_trans (Nat.le_mul_of_pos_left a hq) lo
  have e := Nat.mul_le_mul_left a lo
  rw [Nat.mul_left_comm] at e
  exact array_floor h g (Nat.le_trans (choose_space hq hi u) space) (Nat.le_trans pay e)

end ILR.Joint.Residue
