import ILRMathlib.PrimeComparison
import ILR.Bounds.SuperPay

namespace ILR.FMII.System
open ILR.Joint.Free
open ILR.Joint.Bridge
open ILR.Joint.Residue
variable {n : Nat}

/-- A concrete existential lower bound in the same real nonnegative model.
    The channel budget is n+1. The quotient is taken after multiplication. -/
theorem super_system (hn : threshold 8 ≤ (n+4)/20) :
    ∃ (A : System n (n+1)) (hr : A.LocallyReachable),
      2^(gain ((n+4)/20)*((n+4)/20)/576) ≤ A.lri hr := by
  have : 20≤threshold 8 := by decide
  obtain ⟨A,hr,h⟩ := system_lower (n:=n) (k:=(n+4)/20) (by omega) (by omega)
    (cubeRoot ((n+4)/20))
  exact ⟨A,hr,transfer hn h⟩

theorem super_sandwich (hn : threshold 8 ≤ (n+4)/20) :
    2^(gain ((n+4)/20)*((n+4)/20)/576) ≤ worst n ∧
      worst n ≤ 2^(18 * ((root (Nat.log2 n) + 1) * n)) := by
  have : 20≤threshold 8 := by decide
  have p : 0<n := by omega
  obtain ⟨A,hr,g⟩ := super_system hn
  exact ⟨Nat.le_trans g ((worst_spec p).1 _ A hr),worst_exp p⟩

/-- Every fixed natural base is eventually exceeded at every dimension,
    not merely along a subsequence. -/
theorem exceeds_every_base (B : Nat) (hn : baseThreshold B ≤ n) :
    ∃ (A : System n (n+1)) (hr : A.LocallyReachable), B^n < A.lri hr := by
  obtain ⟨h,e⟩ := base_exceeded B hn
  obtain ⟨A,hr,g⟩ := super_system h
  exact ⟨A,hr,Nat.lt_of_lt_of_le e g⟩

theorem no_fixed_base :
    ¬ ∃ B N : Nat, ∀ n ≥ N, Global n (B^n) := by
  rintro ⟨B,N,h⟩
  let n := max N (baseThreshold B)
  obtain ⟨A,hr,g⟩ := exceeds_every_base (n:=n) B (Nat.le_max_right _ _)
  exact Nat.not_lt_of_le (h n (Nat.le_max_left _ _) _ A hr) g

end ILR.FMII.System
