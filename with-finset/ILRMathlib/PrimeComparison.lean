import ILRMathlib.ScaleComparison
import ILR.Bounds.Primitive

namespace ILR.FMII.System
open ILR.Joint.Free
open ILR.Joint.Bridge
open ILR.Joint.Spectrum
variable {n Y : Nat}

noncomputable def profile (n Y : Nat) := 2^n * n^(count n Y)

theorem profile_cut (hn : 6400 ≤ n) (w : Window n Y) :
    profile n Y ≤ cutValue n ^ 65 ∧ cutValue n ≤ profile n Y ^ 51 := by
  have u := equivalent (by omega) w
  have h : n ≤ n/32*64 := by omega
  have z : 2^n ≤ cutValue n ^ 64 := by
    have e := Nat.pow_le_pow_left (cut_floor n) 64
    rw [← Nat.pow_mul] at e
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) h) e
  constructor
  · rw [show (65:Nat) = 64+1 by decide,Nat.pow_succ]
    exact Nat.mul_le_mul z u.1
  unfold profile
  rw [Nat.mul_pow,← Nat.pow_mul,Nat.mul_comm n 51,Nat.mul_comm]
  exact Nat.le_trans u.2 (Nat.mul_le_mul_right _ (by
    have g := Nat.pow_le_pow_right (Nat.pow_pos (show 0<n by omega) (n:=count n Y)) (by decide : 1≤51)
    simpa using g))

set_option exponentiation.threshold 900000 in
/-- For every admissible integer window: log F(n) is comparable to n+H(n,Y) log n.
    The theorem gives actual integer inequalities rather than asymptotic notation. -/
theorem prime_comparison (hn : cutoff ≤ n) (w : Window n Y) :
    profile n Y ≤ worst n ^ 852930 ∧ worst n ≤ profile n Y ^ 102 := by
  obtain ⟨s,t⟩ := comparable hn
  obtain ⟨u,v⟩ := profile_cut (Nat.max_le.mp hn).1 w
  have a := Nat.le_trans u (Nat.pow_le_pow_left s 65)
  have b := Nat.le_trans t (Nat.pow_le_pow_left v 2)
  rw [← Nat.pow_mul] at a b
  exact ⟨a,b⟩

theorem dyadic_window (n : Nat) : Window n (n*n.log2) :=
  ⟨by omega,Nat.mul_le_mul_left _ (Nat.le_succ _)⟩

end ILR.FMII.System
