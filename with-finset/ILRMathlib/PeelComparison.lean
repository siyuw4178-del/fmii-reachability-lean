import ILRMathlib.TrimComparison
import ILR.Bounds.PeelScale

namespace ILR.FMII.System
open ILR.Joint.Free ILR.Joint.Bridge
variable {n : Nat}

theorem fits (hn : 0<n) : ILR.Joint.Trim.Ceiling n (worst n) := by
  intro D room
  have ht := ((system_exact room D.size).mpr (Nat.le_refl _)).1
  obtain ⟨hr,eq⟩ := fromGraph_exact (net D n) (ports D n) D.size ht (system_exact room)
  have le := (worst_spec hn).1 _ _ hr
  rwa [eq] at le

theorem positive_worst (h : 36≤n) : 0<worst n := by
  obtain ⟨m,A,hr,eq⟩ := attained h
  rw [←eq]
  exact (A.lri_spec hr).1

theorem peel_lower (h : 36≤n) :
    cutValue (n/5) ≤ worst n * (n+1)^(28*square (cubeRoot n)) :=
  ILR.Joint.Trim.compare5 (by omega) (cube_spec n).2 (positive_worst h) (fits (by omega))

theorem compare_peel (h : 36≤n) :
    cutValue n ≤ worst n ^ 25 * (n+1)^(732*square (cubeRoot n)) ∧
    worst n ≤ cutValue n * (n+1)^(9*square (cubeRoot n)+13) :=
  ⟨ILR.Joint.Trim.direct25 (by omega) (cube_spec n).2 (positive_worst h) (fits (by omega)),
    (two_losses h).2⟩

def peelThreshold (r : Nat) := max 36 (max (threshold (732*(r+1))) (threshold (22*r)))

theorem peel_ratios (r : Nat) (hn : peelThreshold r ≤ n) :
    cutValue n ^ r ≤ worst n ^ (25*(r+1)) ∧ worst n ^ r ≤ cutValue n ^ (r+1) := by
  obtain ⟨a,b⟩ := Nat.max_le.mp hn
  obtain ⟨l,u⟩ := Nat.max_le.mp b
  have h := compare_peel a
  exact ILR.Joint.Trim.scaled r l u h.1 h.2

set_option exponentiation.threshold 700 in
theorem trim26 (hn : peelThreshold 25 ≤ n) :
    cutValue n ≤ worst n ^ 26 ∧ worst n ^ 25 ≤ cutValue n ^ 26 := by
  obtain ⟨l,u⟩ := peel_ratios 25 hn
  rw [Nat.mul_comm, Nat.pow_mul] at l
  exact ⟨Nat.le_of_not_lt (fun f => Nat.not_lt_of_le l (Nat.pow_lt_pow_left f (by decide))),u⟩

end ILR.FMII.System