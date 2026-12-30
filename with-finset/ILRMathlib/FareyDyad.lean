import ILRMathlib.Farey
import ILR.Bounds.FareyDyad
namespace ILR.FMII.System
open ILR.Joint.Free
open ILR.Joint.Direct (threshold)
open ILR.Joint.Previsit.Reset (Cap)

theorem reset_cap (n : Nat) : Cap n (pinWorst n) := by
  intro G e
  rw [←e]
  exact farey_cap G

variable {n t : Nat}

set_option exponentiation.threshold 1024 in
/-- Same dimension and one occupied entry in a single input column,
    with a sublinear additive logarithmic loss versus the cut maximum. -/
theorem farey_pinned_compare (hn : threshold t≤n) :
    ∃ e, e*2^t≤n ∧ e^3≤2^87*n^2*n.log2^3 ∧
      cutValue n≤pinWorst n*2^e ∧ pinWorst n≤oneWorst n ∧
      oneWorst n≤worst n ∧ worst n≤cutValue n*2^e := by
  obtain ⟨_,_,h,_⟩ := ILR.Joint.Direct.choose hn
  have v := h.large
  obtain ⟨pos,left,right⟩ := pin_range (show 2≤n by omega)
  obtain ⟨e,g,p,f,l⟩ := ILR.Joint.Previsit.Reset.dyad hn (reset_cap n) pos
  exact ⟨e,g,p,f,left,right,Nat.le_trans (two_losses v).2 (Nat.mul_le_mul_left _ l)⟩

set_option exponentiation.threshold 1024 in
theorem farey_pinned_bits (hn : threshold t≤n) :
    ∀ m, pinWorst n≤m → m≤worst n →
      bitGap m (cutValue n)*2^t≤n ∧ bitGap m (cutValue n)^3≤2^87*n^2*n.log2^3 := by
  intro m left right
  obtain ⟨e,eps,b,p,_,_,q⟩ := farey_pinned_compare hn
  obtain ⟨_,_,h,_⟩ := ILR.Joint.Direct.choose hn
  have v := h.large
  have mp := Nat.lt_of_lt_of_le (pin_range (by omega : 2≤n)).1 left
  have cp : 0<cutValue n := by
    apply Nat.pos_of_ne_zero
    intro u
    rw [u,Nat.zero_mul] at q
    omega
  have h₁ := length_le cp (Nat.le_trans p (Nat.mul_le_mul_right _ left))
  have h₂ := length_le mp (Nat.le_trans right q)
  have gap : bitGap m (cutValue n)≤e := by unfold bitGap;omega
  exact ⟨Nat.le_trans (Nat.mul_le_mul_right _ gap) eps,Nat.le_trans (Nat.pow_le_pow_left gap _) b⟩

end ILR.FMII.System
