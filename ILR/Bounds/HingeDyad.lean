import ILR.Bounds.HingeBill
/-! A two-level denominator palette and a one-dimensional lcm estimate. -/
namespace ILR.Joint.Hinge
open Free Reinvest Fusion
variable {a b c d i j k l m n p q r s t x y z h K Q D R L P : Nat}
  {A B C E M A' B' M' : Row} {G : Graph n} {u v w : Fin n} {S S' T : List (Fin n)}
open Bridge (square cube cut_floor cut_pos absolute absolute_bound largeRow big_cost row_charge)
open Kink.Thin (x_pos y_pos axis)
open Direct (bits mulbits powUp changePow doublePow)


def palm (a b : Nat) := 2^(3*a+b+(b+1)/2+40)
def wide (a : Nat) := 2^(6*a)
def early (a : Nat) := 2^(4*a+28)
noncomputable def totalFee (n a b : Nat) := cutValue n * 2^(20*palm a b)

structure Fine (n a b : Nat) : Prop extends Band n a b where
  width : 4*b≤a

theorem small_log (h : 5≤a) : 4*(a+1)+1≤2^a := by
  induction a with
  | zero => omega
  | succ x ih =>
    by_cases s : x<5
    · have : x=4 := by omega
      subst x;decide
    have := ih (by omega)
    rw [Nat.pow_succ];omega

theorem chooseFine (h : 1152≤n.log2) : Fine n (band n) (slim (band n)) := by
  have g := fixBand h
  refine ⟨g,?_⟩
  have z := g.room
  have t := Nat.log2_self_le (show band n+1≠0 by omega)
  unfold slim bits
  by_cases p : 5≤(band n+1).log2
  · have := small_log p;omega
  omega

namespace Fine
variable (g : Fine n a b)
include g

theorem wideBill (h : Q≤axisMax a b) : 6*bill Q (wide a)≤ample a b := by
  have l : (wide a).log2+1≤2^(b+4) := by
    apply Nat.le_trans (bitSize (a:=6*a))
    rw [Nat.pow_add]
    have := g.approx
    change _≤2^b*16;omega
  have q : Q+512*wide a+1≤2^(6*a+b+42) := by
    apply doublePow _ (Nat.two_pow_pos _)
    exact doublePow h (changePow (mulbits (Nat.le_refl (2^9)) (Nat.le_refl (2^(6*a)))) (by omega))
  exact changePow (mulbits (by decide:6≤2^3) (mulbits (Nat.le_refl (2^11)) (mulbits l q)))
    (j:=6*a+2*b+60) (by omega)

theorem palmBill (h : Q≤palm a b + 1) : 6*bill Q (palm a b)≤early a := by
  have s := g.width;have := g.room
  have l : (palm a b).log2+1≤2^(b+4) := by
    apply Nat.le_trans (bitSize (a:=3*a+b+(b+1)/2+40))
    rw [Nat.pow_add]
    have := g.approx
    change _≤2^b*16;omega
  have q : Q+512*palm a b+1≤2^(3*a+b+(b+1)/2+50) := by
    have w := Nat.two_pow_pos (3*a+b+(b+1)/2+40)
    rw [show 3*a+b+(b+1)/2+50=3*a+b+(b+1)/2+40+10 by omega,Nat.pow_add]
    unfold palm at h ⊢
    change _ ≤ _ * 1024;omega
  exact changePow (mulbits (by decide:6≤2^3) (mulbits (Nat.le_refl (2^11)) (mulbits l q)))
    (j:=4*a+28) (by omega)

theorem wideTax : tax (2*n) (wide a)≤2^(20*palm a b) := by
  have h : 2*n/wide a≤2^(3*a+10) := div_bound g.bound (by omega : 9*a+10≤6*a+(3*a+10))
  exact lift_pow (receipt (Nat.le_refl _)
    (changePow (mulbits g.small h) (j:=3*a+b+(b+1)/2+40) (by omega))
    (changePow (by decide : 4096≤2^12) (by omega : 12≤3*a+b+(b+1)/2+40))) (by unfold palm;omega)

theorem ampleSize : ample a b≤2*n := by
  have := g.width;have := g.room
  exact Nat.le_trans (Nat.le_trans (powUp (by omega : 6*a+2*b+60≤9*a)) g.size) (by omega)

theorem gauge : bits (2*n)*(ample a b/palm a b)≤palm a b := by
  have h : ample a b/palm a b≤2^(3*a+b-(b+1)/2+20) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<palm a b from Nat.two_pow_pos _)
    apply Nat.le_trans (Nat.div_mul_le_self _ _)
    rw [palm,←Nat.pow_add,ample]
    exact powUp (by omega)
  exact changePow (mulbits g.small h) (j:=3*a+b+(b+1)/2+40) (by omega)

theorem palmTax : tax (ample a b) (palm a b)≤2^(20*palm a b) := by
  exact lift_pow (receipt g.ampleSize g.gauge
    (changePow (by decide : 4096≤2^12) (by omega : 12≤3*a+b+(b+1)/2+40))) (by unfold palm;omega)

theorem earliest : mixCost (early a) (2^a)≤2^(20*palm a b) := by
  have h : early a/(2^a+1)≤2^(3*a+28) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos (2^a))
    apply Nat.le_trans (Nat.div_mul_le_self _ _)
    apply Nat.le_trans _ (Nat.mul_le_mul_left _ (Nat.le_succ _))
    rw [←Nat.pow_add,early];exact powUp (by omega)
  have size : early a≤2*n := Nat.le_trans (powUp (by omega : 4*a+28≤6*a+2*b+60)) g.ampleSize
  have w : 2^a*2^a≤palm a b := by rw [←Nat.pow_add,palm];exact powUp (by omega)
  exact lift_pow (receipt size (changePow (mulbits g.small h) (j:=3*a+b+(b+1)/2+40) (by omega))
    w) (by unfold palm;omega)

theorem straight : direct (ample a b) (palm a b)≤2^(20*palm a b) := by
  have cap : ample a b≤2^bits (2*n) := Nat.le_trans g.ampleSize (Nat.le_of_lt Nat.lt_log2_self)
  have le : bits (2*n)*(ample a b/(palm a b+1))≤palm a b := by
    apply Nat.le_trans _ g.gauge
    apply Nat.mul_le_mul_left
    apply (Nat.le_div_iff_mul_le (show 0<palm a b from Nat.two_pow_pos _)).mpr
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_succ _)) (Nat.div_mul_le_self _ _)
  have f := lift_pow (raised cap _) le
  have q := Binomial.period_le (3*palm a b)
  rw [direct,Nat.mul_pow]
  exact lift_pow (mul_pow (mul_pow f f) (mul_pow q q)) (by omega)

end Fine
end ILR.Joint.Hinge
