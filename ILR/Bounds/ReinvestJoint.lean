import ILR.Bounds.ReinvestDyad
/-! Uniform O(sqrt n) additive bit overhead of simultaneous mixed
    and pure periods.  The border term is accounted for separately. -/
namespace ILR.Joint.Reinvest
open Free
variable {a b c d i j k l m n p q r s t u v x y z h K Q D R L P : Nat} {A B C E M : Row}
open Bridge (square cube cut_floor cut_pos absolute absolute_bound largeRow big_cost row_charge)
open Kink.Thin (x_pos y_pos axis)
open Direct (bits mulbits powUp changePow doublePow)

theorem receipt (small : L≤n) (b : bits n*k≤R) (h : j≤R) :
    (L*L)^k*period j ≤ 2^(5*R) := by
  have bound := Nat.le_trans (Nat.le_trans small (Nat.le_succ n)) (show n+1≤2^bits n from Nat.lt_log2_self)
  have q := raised bound k
  rw [Nat.mul_pow]
  exact lift_pow (mul_pow (mul_pow q q) (Binomial.period_le _)) (by omega)

noncomputable def target (n : Nat) := cutValue n*2^(5*root n)

namespace Scale
variable (g : Scale n a)
include g

theorem stamp (e : k≤2^(17*a)) : bits n*k≤root n :=
  Nat.le_trans (changePow (mulbits g.small e) (by omega : a-80+17*a≤18*a)) g.rootSq

theorem taxOK : tax n (maxK a)≤2^(5*root n) := by
  have z := g.room
  have h : n/maxK a≤2^(17*a) := div_bound g.bound (by omega : 36*a+36≤20*a+17*a)
  exact receipt (Nat.le_refl _) (g.stamp h)
    (Nat.le_trans (changePow (by decide : 4096≤2^12) (by omega : 12≤18*a)) g.rootSq)

theorem smallOK : mixCost (reserve a) (2^(9*a))≤2^(5*root n) := by
  have h : reserve a/(2^(9*a)+1)≤2^(17*a) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos (2^(9*a)))
    apply Nat.le_trans (Nat.div_mul_le_self _ _)
    apply Nat.le_trans _ (Nat.mul_le_mul_left _ (Nat.le_succ _))
    rw [←Nat.pow_add]
    exact powUp (by omega)
  have size : reserve a≤n := Nat.le_trans (powUp (by omega : 26*a≤36*a)) g.size
  have w : 2^(9*a)*2^(9*a)≤root n := by
    rw [←Nat.pow_add,show 9*a+9*a=18*a by omega]
    exact g.rootSq
  exact receipt size (g.stamp h) w

theorem facing (hx : 0<x) (xy : x≤y) (side : Side x y A B)
    (w : mass A+mass B+weight M≤n) (ok : Proper M) : JointPay A B M (target n) := by
  by_cases s : weight M≤reserve a
  · exact (simple side w ok s (Nat.two_pow_pos _) (2^(9*a))).raise (Nat.mul_le_mul_left _ g.smallOK)
  by_cases z : mark x y≤maxQ a
  · exact (merge g.pos hx xy (K:=maxK a) (Nat.two_pow_pos _) side w ok
      (Nat.le_trans (g.roomPay z) (by omega))).raise (Nat.mul_le_mul_left _ g.taxOK)
  obtain ⟨hj,r⟩ := g.axisLimits
  exact (extreme g.pos hx side w ok hj (Nat.lt_of_not_ge z) r).raise
    (Nat.le_trans g.extremeSmall (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)))

theorem together (side : Side x y A B) (w : mass A+mass B+weight M≤n)
    (ok : Proper M) : JointPay A B M (target n) := by
  by_cases e : A=[] ∨ B=[]
  · exact vacuous (g.facing (by decide : 0<1) (Nat.le_refl _) (by simp [Side] : Side 1 1 [] [])
      (by simp [mass]; omega) ok) e
  obtain ⟨_,_,i⟩ := Bridge.present (show A≠[] from fun s => e (.inl s))
  obtain ⟨_,_,j⟩ := Bridge.present (show B≠[] from fun s => e (.inr s))
  rcases Nat.le_total x y with l|l
  · exact g.facing (x_pos (side.2 _ j)) l side w ok
  exact flip (g.facing (y_pos (side.1 _ i)) l (Tail.Thin.side_swap side)
    (by rw [Tail.Thin.swap_mass,Tail.Thin.swap_mass];omega) ok)
end Scale

/-- One cut budget for all mixed components and the pure cross-pairs. -/
theorem joint (hn : 4608≤n.log2) (side : Side x y A B)
    (w : mass A+mass B+weight M≤n) (ok : Proper M) :
    ∃P,0<P ∧ P≤cutValue n*2^(5*root n) ∧ Across A B P ∧ ∀w∈M,w.2∣P := by
  obtain ⟨a,g⟩ := choose hn
  exact g.together side w ok

end ILR.Joint.Reinvest
