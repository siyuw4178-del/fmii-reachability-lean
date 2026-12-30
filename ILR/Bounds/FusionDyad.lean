import ILR.Bounds.FusionPack
/-! Scales for the denominator palette. The budget permits 3/2 times
the noncrossing residual: half for mixed and a quarter for parallel cells. -/
namespace ILR.Joint.Fusion
open Free Reinvest
variable {a b c d i j k l m n p q r s t x y z h K Q D R L P : Nat}
  {A B C E M A' B' M' : Row} {G : Graph n} {u v w : Fin n} {S S' T : List (Fin n)}
open Bridge (square cube cut_floor cut_pos absolute absolute_bound largeRow big_cost row_charge)
open Kink.Thin (x_pos y_pos axis)
open Direct (bits mulbits powUp changePow doublePow)


structure Band (n a b : Nat) : Prop where
  room : 128≤a
  size : 2^(9*a)≤n
  bound : 2*n<2^(9*a+10)
  small : bits (2*n)≤2^(b+4)
  approx : a+1≤2^b
  narrow : b≤a+2

def band (n : Nat) := n.log2/9
def slim (a : Nat) := bits (a+1)

theorem fixBand (h : 1152≤n.log2) : Band n (band n) (slim (band n)) := by
  have p : 0<n := by have := Nat.log2_le_self n;omega
  let a := band n
  let b := slim a
  have good : 128≤a := by unfold a band;omega
  have up : 2*n<2^(9*a+10) := by
    rw [show 9*a+10=9*a+9+1 by omega,Nat.pow_succ,Nat.mul_comm 2 n]
    exact Nat.mul_lt_mul_of_pos_right
      (Nat.lt_of_lt_of_le Nat.lt_log2_self (powUp (by unfold a band;omega))) (by decide)
  have approx : a+1≤2^b := Nat.le_of_lt Nat.lt_log2_self
  have small : bits (2*n)≤2^(b+4) := by
    have u : bits (2*n)≤9*a+10 := by
      have v := Nat.log2_self_le (show 2*n≠0 by omega)
      have z := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (Nat.lt_of_le_of_lt v up)
      unfold bits;omega
    rw [Nat.pow_add];change _ ≤ 2^b*16;omega
  exact ⟨good,(Nat.le_log2 (by omega)).mp (by unfold band;omega),
    up,small,approx,Nat.succ_le_succ (Nat.log2_le_self _)⟩

def axK (a : Nat) := 2^(3*a+4)
def axR (a b : Nat) := 2^(3*a-b-30)
def share (a : Nat) := 2^(5*a)
def axisMax (a b : Nat) := 2^(6*a+b+40)
def ample (a b : Nat) := 2^(6*a+2*b+60)
def radix (a b : Nat) := 2^(2*a+b+24)
def loss (a b : Nat) := 2^(4*a+2*b+48)
noncomputable def price (n a b : Nat) := cutValue n * 2^(5*loss a b)

namespace Band
variable (g : Band n a b)
include g

theorem pos : 0<n := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) g.size

theorem roomPay (h : Q≤axisMax a b) : 6*bill Q (share a)≤ample a b := by
  have l : (share a).log2+1≤2^(b+4) := by
    apply Nat.le_trans (bitSize (a:=5*a))
    rw [Nat.pow_add]
    have := g.approx
    change _≤2^b*16;omega
  have q : Q+512*share a+1≤2^(6*a+b+42) := by
    apply doublePow _ (Nat.two_pow_pos _)
    exact doublePow h (changePow (mulbits (Nat.le_refl (2^9)) (Nat.le_refl (2^(5*a)))) (by omega))
  exact changePow (mulbits (by decide:6≤2^3) (mulbits (Nat.le_refl (2^11)) (mulbits l q)))
    (j:=6*a+2*b+60) (by omega)

theorem axLimits : 2*n<cube (axK a+1) ∧ 2*n≤(axR a b+1)*axisMax a b := by
  have := g.narrow;have := g.room
  have bound : 2^(9*a+10)≤axK a*axK a*axK a := by
    rw [axK,←Nat.pow_add,←Nat.pow_add];exact powUp (by omega)
  have p : 2^(9*a+10)=axR a b*axisMax a b := by
    rw [axR,axisMax,←Nat.pow_add];exact congrArg (fun v : Nat => (2:Nat)^v) (by omega)
  refine ⟨Nat.lt_of_lt_of_le g.bound (Nat.le_trans bound ?_),Nat.le_trans (Nat.le_of_lt g.bound) ?_⟩
  · exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)) (Nat.le_succ _)
  rw [p];exact Nat.mul_le_mul_right _ (Nat.le_succ _)

theorem axisPaid : (2*n+1)^charge (axR a b) (axK a)≤cutValue n := by
  have zr := g.room;have zb := g.narrow
  have small : axK a+1≤2^(3*a+5) :=
    doublePow (Nat.le_refl _) (Nat.two_pow_pos _)
  have r : 4*(axR a b+1)+17≤2^(3*a-b-30+5) := by
    have u := doublePow (Nat.le_refl (axR a b)) (Nat.two_pow_pos (3*a-b-30))
    have v : 4*(axR a b+1)≤2^(3*a-b-30+4) :=
      changePow (mulbits (Nat.le_refl (2^2)) u) (by omega)
    exact doublePow v (changePow (by decide : 17≤2^5) (by omega))
  have z : bits (2*n)*charge (axR a b) (axK a) ≤ n/32 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0<32)]
    exact Nat.le_trans (mulbits (mulbits g.small (mulbits r (mulbits small small))) (Nat.le_refl (2^5)))
      (Nat.le_trans (powUp (by omega)) g.size)
  exact Nat.le_trans (Direct.toll _ _) (Nat.le_trans (powUp z) (cut_floor n))

theorem largePaid : tax (2*n) (share a)≤2^(5*loss a b) := by
  have h : 2*n/share a≤2^(4*a+10) := div_bound g.bound (by omega : 9*a+10≤5*a+(4*a+10))
  exact receipt (Nat.le_refl _) (changePow (mulbits g.small h) (j:=4*a+2*b+48) (by omega))
    (changePow (by decide : 4096≤2^12) (by omega : 12≤4*a+2*b+48))

theorem smallPaid : mixCost (ample a b) (radix a b)≤2^(5*loss a b) := by
  have h : ample a b/(radix a b+1)≤2^(4*a+b+36) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos (radix a b))
    apply Nat.le_trans (Nat.div_mul_le_self _ _)
    apply Nat.le_trans _ (Nat.mul_le_mul_left _ (Nat.le_succ _))
    rw [radix,←Nat.pow_add,ample]
    exact powUp (by omega)
  have := g.narrow;have := g.room
  have size : ample a b≤2*n := Nat.le_trans
    (Nat.le_trans (powUp (by omega : 6*a+2*b+60≤9*a)) g.size) (by omega)
  have w : radix a b*radix a b≤loss a b := by
    rw [radix,←Nat.pow_add,loss];exact powUp (by omega)
  exact receipt size (changePow (mulbits g.small h) (j:=4*a+2*b+48) (by omega)) w

end Band
end ILR.Joint.Fusion
