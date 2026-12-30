import ILRMathlib.PrevisitDyad
import ILR.Bounds.PrevisitFastDyad
namespace ILR.FMII.System
open ILR.Joint.Free
open ILR.Joint.Direct (threshold)
open ILR.Joint.Previsit (Cap)
variable {n t : Nat}

set_option exponentiation.threshold 1024 in
/-- Same dimension and one occupied entry in a single input column,
    with a sublinear additive logarithmic loss versus the cut maximum. -/
theorem fast_pinned_compare (hn : threshold (t+26)≤n) :
    ∃ e, e*2^t≤n ∧ e^12≤2^624*n^10*n.log2^9 ∧
      cutValue n≤pinWorst n*2^e ∧ pinWorst n≤oneWorst n ∧
      oneWorst n≤worst n ∧ worst n≤cutValue n*2^e := by
  obtain ⟨_,_,h,_⟩ := ILR.Joint.Direct.choose hn
  have v := h.large
  obtain ⟨pos,left,right⟩ := pin_range (show 2≤n by omega)
  obtain ⟨e,g,p,f,l⟩ := ILR.Joint.Previsit.Fast.dyad hn (pin_cap (by omega)) pos
  exact ⟨e,g,p,f,left,right,Nat.le_trans (two_losses v).2 (Nat.mul_le_mul_left _ l)⟩

set_option exponentiation.threshold 1024 in
theorem fast_pinned_bits (hn : threshold (t+26)≤n) :
    ∀ m, pinWorst n≤m → m≤worst n →
      bitGap m (cutValue n)*2^t≤n ∧ bitGap m (cutValue n)^12≤2^624*n^10*n.log2^9 := by
  intro m left right
  obtain ⟨e,eps,b,p,_,_,q⟩ := fast_pinned_compare hn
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
