import ILRMathlib.DirectBudget
import ILR.Bounds.OrbitDyad

namespace ILR.FMII.System
open ILR.Joint.Free
open ILR.Joint.Direct (threshold Scale errorBits cutoff cutoff_pos)

variable {n t : Nat}

/- A same-dimension comparison with additive o(n) error in bit length.
    The error to the twelfth power is bounded without real exponents.
    The threshold suffices and is not optimized. -/
set_option exponentiation.threshold 512 in
theorem sublinear_compare (hn : threshold t ≤ n) :
    ∃ e : Nat, e*2^t ≤ n ∧ e^12 ≤ 2^360*n^10*n.log2^21 ∧
      cutValue n ≤ worst n*2^e ∧ worst n ≤ cutValue n*2^e := by
  obtain ⟨a,b,h,v⟩ := ILR.Joint.Direct.choose hn
  obtain ⟨p,q⟩ := direct_same_budget h.large (cutoff_pos a b) h.safe
  exact ⟨errorBits a b,h.sublinear v,h.sharp,
    Nat.le_trans p (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h.loss_le)),
    Nat.le_trans q (Nat.mul_le_mul_left _ h.upper)⟩

theorem length_le {x y e : Nat} (b : 0<x) (h : x≤y*2^e) :
    x.log2≤y.log2+e := by
  have c : x≠0 := Nat.ne_of_gt b
  have t := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.log2_self_le c) h)
    (Nat.mul_lt_mul_of_pos_right Nat.lt_log2_self (Nat.pow_pos (by decide)))
  rw [←Nat.pow_add] at t
  have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp t
  omega

def bitGap (x y : Nat) := (x.log2 - y.log2)+(y.log2 - x.log2)

set_option exponentiation.threshold 512 in
theorem additive_bits (hn : threshold t≤n) :
    bitGap (worst n) (cutValue n)*2^t≤n ∧
    bitGap (worst n) (cutValue n)^12 ≤ 2^360*n^10*n.log2^21 := by
  obtain ⟨e,eps,b,p,q⟩ := sublinear_compare hn
  obtain ⟨_,_,h,_⟩ := ILR.Joint.Direct.choose hn
  obtain ⟨_,A,hr,g⟩ := attained h.large
  have hp : 0<worst n := g ▸ (A.lri_spec hr).1
  have cp : 0<cutValue n := by
    apply Nat.pos_of_ne_zero
    intro u
    rw [u,Nat.zero_mul] at q
    omega
  have u := length_le cp p
  have v := length_le hp q
  have gap : bitGap (worst n) (cutValue n)≤e := by unfold bitGap;omega
  exact ⟨Nat.le_trans (Nat.mul_le_mul_right _ gap) eps,Nat.le_trans (Nat.pow_le_pow_left gap _) b⟩

/-- For every binary precision, all sufficiently large equal budgets work. -/
theorem gap_little_o (t : Nat) :
    ∃ N : Nat, ∀ n≥N, bitGap (worst n) (cutValue n)*2^t≤n :=
  ⟨threshold t,fun _ hn => (additive_bits hn).1⟩

end ILR.FMII.System