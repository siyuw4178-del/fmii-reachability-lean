import ILRMathlib.Sandwich
import ILR.Bounds.ScaleLoss

namespace ILR.FMII.System
open ILR.Joint.Free
open ILR.Joint.Bridge
variable {n : Nat}

/-- Both integer losses are powers of n+1 with exponents O(n^(2/3)).
    It follows by taking logarithms that each additive loss is O(n^(2/3) log n). -/
theorem two_losses (hn : 36≤n) :
    cutValue ((n+4)/20) ≤ worst n * (n+1)^(4*square (cubeRoot n)) ∧
    worst n ≤ cutValue n * (n+1)^(9*square (cubeRoot n)+13) := by
  have z := sandwich hn (cubeRoot n) (cubeRoot n) (cubeRoot n)
  have hi := (cube_spec n).2
  exact ⟨Nat.le_trans z.1 (Nat.mul_le_mul_left _ (overhead_power (by omega) hi)),
     Nat.le_trans z.2 (upper_power (by omega) hi)⟩

def cutoff := max 6400 (max (threshold 22) (threshold (2*loss (81*81))))

set_option exponentiation.threshold 14000 in
/-- Same argument n on *both* sides. This is a comparison of integer powers,
    not a claim that the true optimal logarithmic order is known. -/
theorem comparable (hn : cutoff≤n) :
    cutValue n ≤ worst n ^ 13122 ∧ worst n ≤ cutValue n ^ 2 := by
  obtain ⟨h,g⟩ := Nat.max_le.mp hn
  obtain ⟨l,r⟩ := Nat.max_le.mp g
  have q := sandwich (n:=n) (by omega) (cubeRoot n) (cubeRoot n) (cubeRoot n)
  exact ⟨bottom_absorb h r q.1,by rw [Nat.pow_two];exact top_absorb (by omega) l q.2⟩

theorem cutoff_eq : cutoff = 317881984201512699498824789272350425918212890625 := by decide

private theorem pull_power {s t m : Nat} (hm : m≠0)
    (h : 2^s ≤ t^m) : 2^(s/m) ≤ t := by
  have g : (2^(s/m))^m ≤ t^m := by
    rw [← Nat.pow_mul]
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _)) h
  exact Nat.le_of_not_lt (fun f => Nat.not_lt_of_le g (Nat.pow_lt_pow_left f hm))

theorem exp_floor (hn : cutoff≤n) : 2^(n/419904) ≤ worst n := by
  have g := pull_power (m:=13122) (by decide) (Nat.le_trans (cut_floor n) (comparable hn).1)
  rwa [Nat.div_div_eq_div_mul] at g

end ILR.FMII.System
