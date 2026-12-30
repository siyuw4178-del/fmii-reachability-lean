import ILR.Bounds.Signature
import ILR.Bounds.Surgery

namespace ILR.Joint

variable {n m C D P : Nat} {G : Graph n} {U : InputSupport n} {A : Inputs n m}

theorem horizon_pos (hp : 0<P) : 0 < horizon n C P :=
  Nat.mul_pos (Nat.mul_pos (by decide) hp) (Nat.succ_pos _)

/-- Invariance must be uniform over ALL endpoints, not merely the desired
    endpoint. Both coordinates include the initial colored input edge. -/
def Invariant (G : Graph n) (U : InputSupport n) (D P : Nat) : Prop :=
  ∀ x y i j, Signature n D P x y i j →
    ∀ v, InputWalk G U x y v ↔ InputWalk G U i j v

theorem Invariant.compressible (H : Invariant G U D P)
    (hn : 0<n) (hp : 0<P) (hC : D+2*n<C) :
    Surgery.Compressible G U (horizon n C P) := by
  intro x y s big pt
  obtain ⟨i,j,le,ly,small,sig⟩ := representative hn hp hC x y
  have h := (H _ _ _ _ sig s).mp (inputPoint_iff.mp pt).1
  refine ⟨i,j,le,ly,?_,by omega,h,fun v w => (H _ _ _ _ sig v).mpr w⟩
  cases h <;> omega

theorem bound (hn : 0<n) (hp : 0<P) (hC : D+2*n<C)
    (h : ∀ r, Invariant G (A r) D P) (hr : LocallyReachable G A) :
    IsReachableIn G A (horizon n C P) :=
  Surgery.bound (horizon_pos hp) (fun r => (h r).compressible hn hp hC) hr

end ILR.Joint
