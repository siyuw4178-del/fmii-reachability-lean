import ILR.Bounds.ReinvestExtreme
/-! Integer scale choices with fixed power slack for old crossings
    near an axis and for the denominator palette. -/
namespace ILR.Joint.Reinvest
open Free
variable {a b c d i j k l m n p q r s t u v x y z h K Q D R L P : Nat} {A B C E M : Row}
open Bridge (square cube cut_floor cut_pos absolute absolute_bound largeRow big_cost row_charge)
open Kink.Thin (x_pos y_pos axis)
open Direct (bits mulbits powUp changePow doublePow)

structure Scale (n a : Nat) : Prop where
  room : 128≤a
  size : 2^(36*a)≤n
  bound : n<2^(36*a+36)
  small : bits n≤2^(a-80)

theorem gap (h : 128≤a) : 36*a+36≤2^(a-80) := by
  induction a with
  | zero => omega
  | succ a ih =>
    by_cases y : a<128
    · have : a=127 := by omega
      subst a;decide
    have := ih (by omega)
    rw [show a+1-80=a-80+1 by omega,Nat.pow_succ]
    omega

theorem choose (h : 4608≤n.log2) : ∃a, Scale n a := by
  have p : 0<n := by have := Nat.log2_le_self n;omega
  let a := n.log2/36
  have pa : 128≤a := by unfold a;omega
  exact ⟨a,pa,(Nat.le_log2 (by omega)).mp (by unfold a;omega),
     Nat.lt_of_lt_of_le Nat.lt_log2_self (powUp (by unfold a;omega)),
     Nat.le_trans (by unfold bits a;omega) (gap pa)⟩

theorem div_bound (u : n<2^a) (e : a≤b+c) : n/2^b≤2^c := by
  have t := Nat.div_mul_le_self n (2^b)
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos b)
  rw [←Nat.pow_add]
  exact Nat.le_trans t (changePow (Nat.le_of_lt u) (by omega))

theorem bitSize {a : Nat} : bits (2^a)≤a+1 := by
  have h : (2^a).log2≤a :=
    (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (Nat.log2_self_le (Nat.ne_of_gt (Nat.two_pow_pos a)))
  unfold bits;omega

def axisK (a : Nat) := 2^(12*a+12)
def axisR (a : Nat) := 2^(11*a+36)
def sq (a : Nat) := 2^(18*a)
def maxK (a : Nat) := 2^(20*a)
def maxQ (a : Nat) := 2^(25*a)
def reserve (a : Nat) := 2^(26*a)

namespace Scale
variable (g : Scale n a)
include g

theorem pos : 0<n := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) g.size

theorem roomPay (h : Q≤maxQ a) : 2*bill Q (maxK a)≤reserve a := by
  have z := g.room
  have l : (maxK a).log2+1≤2^(a-80) := Nat.le_trans (bitSize (a:=20*a))
    (Nat.le_trans (by omega : 20*a+1≤36*a+36) (gap z))
  have q : Q+512*maxK a+1≤2^(25*a+2) := by
    apply doublePow _ (Nat.two_pow_pos _)
    exact doublePow h (changePow (mulbits (Nat.le_refl (2^9)) (Nat.le_refl (2^(20*a)))) (by omega))
  exact changePow (mulbits (Nat.le_refl (2^1)) (mulbits (Nat.le_refl (2^11)) (mulbits l q)))
    (j:=26*a) (by omega)

theorem axisLimits : n<cube (axisK a+1) ∧ n≤(axisR a+1)*maxQ a := by
  have bound : 2^(36*a+36)=axisK a*axisK a*axisK a := by
    rw [axisK,←Nat.pow_add,←Nat.pow_add];exact congrArg (fun v : Nat => (2:Nat)^v) (by omega)
  have p : 2^(36*a+36)=axisR a*maxQ a := by
    rw [axisR,maxQ,←Nat.pow_add];exact congrArg (fun v : Nat => (2:Nat)^v) (by omega)
  refine ⟨Nat.lt_of_lt_of_le g.bound ?_,Nat.le_trans (Nat.le_of_lt g.bound) ?_⟩
  · rw [bound]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)) (Nat.le_succ _)
  rw [p];exact Nat.mul_le_mul_right _ (Nat.le_succ _)

theorem extremeSmall : (n+1)^charge (axisR a) (axisK a)≤cutValue n := by
  have zr := g.room
  have small : axisK a+1≤2^(12*a+13) :=
    doublePow (Nat.le_refl _) (Nat.two_pow_pos _)
  have r : 4*(axisR a+1)+17≤2^(11*a+41) := by
    have u := doublePow (Nat.le_refl (axisR a)) (Nat.two_pow_pos (11*a+36))
    have v : 4*(axisR a+1)≤2^(11*a+40) :=
      changePow (mulbits (Nat.le_refl (2^2)) u) (by omega)
    exact doublePow v (changePow (by decide : 17≤2^5) (by omega))
  have z : bits n*charge (axisR a) (axisK a) ≤ n/32 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0<32)]
    exact Nat.le_trans (mulbits (mulbits g.small (mulbits r (mulbits small small))) (Nat.le_refl (2^5)))
      (Nat.le_trans (powUp (by omega)) g.size)
  exact Nat.le_trans (Direct.toll _ _) (Nat.le_trans (powUp z) (cut_floor n))

theorem rootSq : sq a≤root n := by
  have s : sq a*sq a≤n := by
    rw [sq,←Nat.pow_add,show 18*a+18*a=36*a by omega]
    exact g.size
  apply Nat.le_of_not_lt
  intro t
  exact Nat.not_lt_of_le (Nat.le_trans (Nat.mul_le_mul t t) s) (root_spec n).2

end Scale
end ILR.Joint.Reinvest
