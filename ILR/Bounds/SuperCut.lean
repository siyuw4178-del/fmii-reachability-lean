import ILR.Bounds.PrimitiveSaving

namespace ILR.Joint.Residue
open Free Bridge Spectrum
variable {a b c d i j k l n m x y r s t p q Y : Nat} {A B : Row} {L : List Nat}

noncomputable def gain (n : Nat) := root (n.log2.log2-5)

theorem gain_spec (n : Nat) :
    gain n * gain n ≤ n.log2.log2-5 ∧ n.log2.log2 < (gain n+1)*(gain n+1)+5 := by
  obtain ⟨h,g⟩ := root_spec (n.log2.log2-5)
  exact ⟨h, by unfold gain;omega⟩

theorem sqrt_at_least (h : a*a ≤ n) : a ≤ root n := by
  have g := (root_spec n).2
  apply Nat.le_of_not_lt
  intro f
  exact Nat.not_lt_of_le (Nat.le_trans (Nat.mul_le_mul f f) h) g

theorem choose_parameters (h : 0<q) (w : q*q+5 ≤ n.log2.log2) :
    40 ≤ root (n/18) ∧ period (2^(q*q)) ≤ root (n/18) ∧
    18*(root (n/18)*root (n/18)) ≤ n ∧ n ≤ 72*(root (n/18)*root (n/18)) := by
  have f := Nat.mul_pos h h
  have l : 0<n.log2 := by have := Nat.log2_le_self n.log2;omega
  have p : 0<n := by have := Nat.log2_le_self n;omega
  have r := (Nat.le_log2 (by omega : n.log2≠0)).mp w
  rw [Nat.pow_add,Nat.mul_comm] at r
  have b := Nat.pow_le_pow_right (by decide : 2>0) (show 1≤q*q by omega)
  have g := (Nat.le_log2 (by omega : n≠0)).mp (Nat.le_refl _)
  have high : 2^64≤n := (Nat.le_log2 (by omega)).mp (by omega)
  have sq : 40 ≤ root (n/18) := sqrt_at_least (by omega)
  have u := Binomial.period_le (2^(q*q))
  have s := Nat.mul_le_mul (show 18≤2^5 by decide) (Nat.mul_le_mul u u)
  rw [←Nat.pow_add,←Nat.pow_add] at s
  have z := Nat.le_trans s (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) g)
  have le := sqrt_at_least ((Nat.le_div_iff_mul_le (show 0<18 by decide)).mpr
    (by rw [Nat.mul_comm];exact z : period (2^(q*q))*period (2^(q*q))*18 ≤ n))
  obtain ⟨left,right⟩ := root_spec (n/18)
  have c : root (n/18)+1 ≤ 2*root (n/18) := by omega
  have e := Nat.mul_le_mul c c
  rw [Nat.mul_mul_mul_comm] at e
  exact ⟨sq,le,by omega,by omega⟩

/-- Uniform lower bound: q grows like the square root of the double logarithm.
    The proof uses only element-counting, recurrence bounds for lcm, and divisibility. -/
theorem super_cut (n : Nat) :
    2^(gain n*n/288) ≤ cutValue n := by
  let q := gain n
  by_cases z : q=0
  · change 2^(q*n/288) ≤ _
    rw [z,Nat.zero_mul,Nat.zero_div,Nat.pow_zero];exact cut_pos n
  have h : 0<q := by omega
  have w : q*q≤n.log2.log2-5 := (gain_spec n).1
  have f := Nat.mul_pos h h
  obtain ⟨a,b,c,d⟩ := choose_parameters h (n:=n) (by omega)
  apply saving h a b c
  have u := Nat.mul_le_mul_left q d
  rw [Nat.mul_left_comm] at u
  change 4*(q*n/288) ≤ _
  omega

end ILR.Joint.Residue
