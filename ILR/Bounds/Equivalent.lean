import ILR.Bounds.CountBudget

namespace ILR.Joint.Spectrum
open Free Bridge
variable {a b c d i j k l n m x y r s t p q Y : Nat} {A B : Row} {L : List Nat}

theorem raw_cut (hn : 0<n) : cutValue n ≤ 2^(5*(width n*n)) := by
  obtain ⟨hr,_,size,_⟩ := width_spec hn
  have raw := cut_upper hn (width n*n)
  have heavy := wide hn (Nat.le_of_lt size)
  unfold truncCost at raw
  rw [Nat.mul_pow] at raw
  exact Nat.le_trans raw (lift_pow (mul_pow (mul_pow heavy heavy) (Binomial.period_le _)) (by omega))

theorem spec_width (hn : 2≤n) :
    1≤n.log2 ∧ n.log2+1 ≤ width n * width n ∧ width n * width n ≤ 4*n.log2 := by
  have h : 1≤n.log2 := (Nat.le_log2 (by omega : n≠0)).mpr hn
  obtain ⟨a,b⟩ := root_spec n.log2
  let k := root n.log2
  have z : 0<k := by
    by_cases e : k=0
    · unfold k at e;rw [e] at b;omega
    omega
  have u := Nat.mul_le_mul (show k+1≤2*k by omega) (show k+1≤2*k by omega)
  rw [Nat.mul_mul_mul_comm] at u
  exact ⟨h,b,Nat.le_trans u (Nat.mul_le_mul_left _ a)⟩

theorem count_width (hn : 2≤n) (Y : Nat) :
    width n * count n Y ≤ 20*n := by
  have log := (Nat.le_log2 (n:=n) (k:=n.log2) (by omega)).mp (Nat.le_refl _)
  have u := Nat.le_trans (Nat.pow_le_pow_left log (count n Y))
    (Nat.le_trans (lower_count _ _) (raw_cut (by omega)))
  rw [← Nat.pow_mul] at u
  have v := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp u
  obtain ⟨l,_,r⟩ := spec_width hn
  have z := Nat.mul_le_mul_left (width n) v
  rw [Nat.mul_left_comm,Nat.mul_left_comm (width n) 5,← Nat.mul_assoc (width n) (width n)] at z
  have w := Nat.le_trans z (Nat.mul_le_mul_left 5 (Nat.mul_le_mul_right n r))
  rw [Nat.mul_assoc 4,← Nat.mul_assoc 5,Nat.mul_left_comm (5*4)] at w
  exact Nat.le_of_mul_le_mul_left w l

def Window (n Y : Nat) := n*n.log2 ≤ 2*Y ∧ Y≤n*(n.log2+1)

theorem window_heavy (hn : 2≤n) (w : Window n Y) :
    (n*n)^(n*n/(4*(Y+1))) ≤ 2^(2*n) := by
  let j := n*n/(4*(Y+1))
  have l := (spec_width hn).1
  have g := (Nat.log2_lt (by omega : n≠0)).mp (Nat.lt_succ_self _)
  have small : n*(n.log2+1) ≤ 4*(Y+1) := by
    have := Nat.le_mul_of_pos_right n l
    have := w.1
    rw [Nat.mul_succ];omega
  have cost := Nat.le_trans (Nat.mul_le_mul_right j small) (Nat.mul_div_le _ _)
  rw [Nat.mul_assoc n] at cost
  have scale := Nat.le_of_mul_le_mul_left cost (by omega)
  rw [Nat.mul_pow,Nat.two_mul]
  have one := lift_pow (raised (Nat.le_of_lt g) j) scale
  exact mul_pow one one

theorem window_light (hn : 2≤n) (w : Window n Y) :
    Y^(count n Y) ≤ n^(count n Y)*2^(40*n) := by
  have c := (spec_width hn).2.1
  have b : width n≤2^(width n) := Nat.le_of_lt Nat.lt_two_pow_self
  have p := Nat.le_trans c (mul_pow b b)
  have h := Nat.pow_le_pow_left w.2 (count n Y)
  rw [Nat.mul_pow] at h
  apply Nat.le_trans h
  apply Nat.mul_le_mul_left
  apply lift_pow (raised p _)
  rw [Nat.add_mul]
  have := count_width hn Y;omega

/-- Main integer reduction for the number of *distinct* eligible large primes.
    The 51n additive loss is measured on the base-two logarithmic scale. -/
theorem equivalent (hn : 2≤n) (w : Window n Y) :
    n^(count n Y) ≤ cutValue n ∧ cutValue n ≤ n^(count n Y)*2^(51*n) := by
  refine ⟨lower_count _ _,?_⟩
  have l := (spec_width hn).1
  have := w.1
  have t := Nat.le_mul_of_pos_right n l
  have upper := upper_count (n:=n) (Y:=Y) (by omega) (by omega)
  have g := Nat.le_trans upper (Nat.mul_le_mul
    (Nat.mul_le_mul (window_light hn w) (raised (Binomial.period_le n) 3))
    (window_heavy hn w))
  rw [Nat.mul_assoc (n^_),Nat.mul_assoc (n^_),← Nat.pow_add,← Nat.pow_add] at g
  rwa [show 40*n+3*n*3+2*n=51*n by omega] at g

end ILR.Joint.Spectrum
