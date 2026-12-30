import ILRMathlib.FareyDyad
import ILRMathlib.SuperExponential
import ILRMathlib.Charge
import ILRMathlib.Orthant
import ILRMathlib.MatrixSanity
open ILR ILR.FMII ILR.FMII.System ILR.Joint ILR.Joint.Free ILR.Joint.Residue
#check column_support
#print axioms column_support
#check positive_cone_iff
#print axioms positive_cone_iff
#check cone_iff
#print axioms cone_iff
#check image_iff_graph
#print axioms image_iff_graph
#check realize_cone
#print axioms realize_cone
#check lri_spec
#print axioms lri_spec
#check lri_min
#print axioms lri_min
#check worst_spec
#print axioms worst_spec
#check attained
#print axioms attained
#check cut_spec
#print axioms cut_spec
#check pin_spec
#print axioms pin_spec
#check farey_pinned_compare
#print axioms farey_pinned_compare
#check farey_pinned_bits
#print axioms farey_pinned_bits
#check charge_upper
#print axioms charge_upper
#check charge_polynomial
#print axioms charge_polynomial
#check gain_spec
#print axioms gain_spec
#check root_spec
#print axioms root_spec
#check super_system
#print axioms super_system
#check super_sandwich
#print axioms super_sandwich
#check exceeds_every_base
#print axioms exceeds_every_base
#check no_fixed_base
#print axioms no_fixed_base

#print PinOnly
#print Global
#print CutEnvelope
#print Side
#print gain
#print ILR.Joint.Direct.threshold
#print ILR.Joint.Bridge.threshold
#print ColumnIndex
#print LocallyReachable
#print ILR.FMII.System.column
#check column_eq_response
#print axioms column_eq_response
#print axioms super_cut
#print axioms ILR.Joint.Residue.transfer

set_option exponentiation.threshold 1024 in
theorem audited_same_budget {n : Nat} (hn : ILR.Joint.Direct.threshold 0 ≤ n) :
    ∃ e : Nat, e^3 ≤ 2^87*n^2*n.log2^3 ∧
      2^(gain n*n/288) ≤ cutValue n ∧ cutValue n ≤ pinWorst n*2^e ∧
      pinWorst n ≤ oneWorst n ∧ oneWorst n ≤ worst n ∧ worst n ≤ cutValue n*2^e ∧
      2^(gain n*n/288 - e) ≤ pinWorst n := by
  obtain ⟨e,_,b,p,q,u,v⟩ := farey_pinned_compare hn
  refine ⟨e,b,super_cut n,p,q,u,v,?_⟩
  by_cases h : e ≤ gain n*n/288
  · apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide) : 0 < (2:Nat)^e)
    rw [← Nat.pow_add, Nat.sub_add_cancel h]
    exact (super_cut n).trans p
  · rw [Nat.sub_eq_zero_of_le (by omega : gain n*n/288 ≤ e), Nat.pow_zero]
    have hp := (super_cut n).trans p
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, Nat.zero_mul] at hp
    exact Nat.not_lt_of_le hp (Nat.pow_pos (by decide))
#print axioms audited_same_budget
