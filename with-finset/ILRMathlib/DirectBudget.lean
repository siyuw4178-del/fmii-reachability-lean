import ILRMathlib.DirectOrbit
import ILR.Bounds.OrbitLoss

namespace ILR.FMII.System
open ILR.Joint.Free
open ILR.Joint.Bridge (square cubeRoot)
open ILR.Joint.Direct (extra loss Tops)
variable {n z : Nat}

theorem direct_tops (n : Nat) : Tops n (worst n) := fun F => direct_bound F

/-- Explicit integer bounds, with the same dimension n on both sides.
    The parameter z is the threshold at which long vectors are paid separately. -/
theorem direct_same_budget (hn : 36≤n) (hz : 0<z) (safe : 10*extra n z≤n) :
    cutValue n ≤ worst n*2^loss n z ∧
    worst n ≤ cutValue n * (n+1)^(9*square (cubeRoot n)+13) := by
  obtain ⟨_,A,h,g⟩ := attained hn
  have hp : 0<worst n := g ▸ (A.lri_spec h).1
  exact ⟨ILR.Joint.Direct.compare (direct_tops n) hp hz (by omega) safe,(two_losses hn).2⟩

end ILR.FMII.System