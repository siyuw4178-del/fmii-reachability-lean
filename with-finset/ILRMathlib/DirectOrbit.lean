import ILRMathlib.Pinned
import ILR.Bounds.OrbitGraph

namespace ILR.FMII.System
open ILR.Joint.Direct
variable {n : Nat}

theorem direct_system (F : Rig) (space : F.W+(F.k*F.k+3)*F.M≤n) :
    ∃ (A : System n (n+1)) (hr : A.LocallyReachable),
      A.lri hr=F.M*(Nat.lcm F.P F.Q+1) := by
  obtain ⟨hr,eq⟩ := fromGraph_exact (net F n) (ports F n) F.size F.size_pos (graph_exact F space)
  exact ⟨_,hr,eq⟩

theorem direct_bound (F : Rig) (space : F.W+(F.k*F.k+3)*F.M≤n) :
    F.P ≤ worst n := by
  obtain ⟨A,h,eq⟩ := direct_system F space
  have := F.large
  have l := Nat.le_mul_of_pos_left F.M (show 0<F.k*F.k+3 by omega)
  have b := (worst_spec (n:=n) (by omega)).1 _ A h
  rw [eq] at b
  have w := Nat.le_mul_of_pos_left (Nat.lcm F.P F.Q+1) (show 0<F.M by omega)
  have j : F.P≤F.wait := Nat.le_of_dvd F.wait_pos (Nat.dvd_lcm_left _ _)
  unfold Rig.wait at j
  omega

end ILR.FMII.System