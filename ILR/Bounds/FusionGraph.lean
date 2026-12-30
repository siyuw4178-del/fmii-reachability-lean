import ILR.Bounds.FusionPay
/-! Unconditional same-budget upper error O(n^(4/9) (log n)^2).
All exponents are explicit naturals. -/
namespace ILR.Joint.Fusion
open Free Reinvest
variable {a b c d i j k l m n p q r s t x y z h K Q D R L P : Nat}
  {A B C E M A' B' M' : Row} {G : Graph n} {u v w : Fin n} {S S' T : List (Fin n)}
open Bridge (square cube cut_floor cut_pos absolute absolute_bound largeRow big_cost row_charge)
open Kink.Thin (x_pos y_pos axis)
open Direct (bits mulbits powUp changePow doublePow)


def bitsLoss (n : Nat) := 16*loss (band n) (slim (band n))

namespace Band
variable (g : Band n a b)
include g

theorem big : bits n≤loss a b ∧ 8≤loss a b := by
  have l : bits n≤bits (2*n) := by
    have t := (Nat.le_log2 (show 2*n≠0 by have := g.pos;omega)).mpr
      (Nat.le_trans (Nat.log2_self_le (Nat.ne_of_gt g.pos)) (show n≤2*n by omega))
    unfold bits;omega
  exact ⟨Nat.le_trans l (changePow g.small (by omega: b+4≤4*a+2*b+48)),
    powUp (by omega:3≤4*a+2*b+48)⟩

theorem budget (G : Graph n) : EdgeBudget G n (capFee n a b) := by
  refine ⟨Nat.mul_pos (by decide) (Nat.mul_pos g.pos (Nat.mul_pos (cut_pos _)
    (Nat.two_pow_pos _))),?_⟩
  intro x y par
  obtain ⟨A,B,M,p⟩ := ledger (all_scc G) par
    (show Closed G (List.finRange n) from fun _ _ _ _ => by simp [List.finRange])
  exact g.pay par p

theorem cost : Free.cap n n (capFee n a b)≤cutValue n * 2^(16*loss a b) := by
  obtain ⟨length,sm⟩ := g.big
  have l : n+1≤2^bits n := Nat.lt_log2_self
  have h := g.pos
  have m : n≤2^loss a b := lift_pow (Nat.le_of_lt Nat.lt_log2_self) length
  have high : capFee n a b≤cutValue n * 2^(7*loss a b) := by
    rw [capFee,price,Nat.mul_left_comm n,Nat.mul_left_comm 60]
    apply Nat.mul_le_mul_left
    exact lift_pow (mul_pow (by decide : 60≤2^6) (mul_pow m
      (Nat.le_refl (2^(5*loss a b))))) (by omega)
  have b' : barrier n n≤cutValue n * 2^(10*loss a b) := by
    apply Nat.le_trans _ (Nat.le_mul_of_pos_left _ (cut_pos _))
    exact Nat.le_trans (Bridge.barrier_cost h) (lift_pow (raised l _) (by omega))
  have k : 4*n≤2^(2+loss a b) := mul_pow (Nat.le_refl (2^2)) m
  have amount : barrier n n + capFee n a b ≤ cutValue n * 2^(10*loss a b+1) := by
    have q := Nat.le_trans high
      (Nat.mul_le_mul_left _ (powUp (by omega : 7*loss a b≤10*loss a b)))
    rw [Nat.pow_succ,←Nat.mul_assoc]
    omega
  apply Nat.le_trans (Nat.mul_le_mul k amount)
  rw [Nat.mul_left_comm,←Nat.pow_add]
  exact Nat.mul_le_mul_left _ (powUp (by omega))

end Band

theorem graph_limit (hn : 1152≤n.log2) (G : Graph n) (U : Inputs n m) :
    LocallyReachable G U ↔ IsReachableIn G U (cutValue n*2^bitsLoss n) := by
  have g := fixBand hn
  exact ⟨fun h => extend_coverage ((edge_iff (all_scc G) g.pos (g.budget G) U).mp h)
    g.cost,fun h => ⟨_,h⟩⟩

theorem shape (a b : Nat) : 16*loss a b = 2^52*2^(4*a)*(2^b)^2 := by
  rw [loss,show 16=2^4 by decide,←Nat.pow_add,←Nat.pow_mul,←Nat.pow_add,←Nat.pow_add]
  exact congrArg (fun v : Nat => (2:Nat)^v) (by omega)

set_option exponentiation.threshold 512 in
theorem exponent (n : Nat) (hn : 0<n) : (bitsLoss n)^9≤(2^54)^9 * n^4 * (n.log2+1)^18 := by
  let a := band n
  let b := slim a
  have h : 2^(9*a)≤n := (Nat.le_log2 (Nat.ne_of_gt hn)).mp (by unfold a band;omega)
  have e : 2^b≤2*(n.log2+1) := by
    have u := Nat.log2_self_le (show a+1≠0 by omega)
    unfold b slim bits;rw [Nat.pow_succ]
    have r : a≤n.log2 := by unfold a band;omega
    omega
  have w : bitsLoss n=2^52*2^(4*a)*(2^b)^2 := shape a b
  have sz : (2^(4*a))^9≤n^4 := by
    apply Nat.le_trans _ (Nat.pow_le_pow_left h 4)
    rw [←Nat.pow_mul,←Nat.pow_mul]
    exact powUp (by omega)
  rw [w,Nat.mul_pow,Nat.mul_pow]
  apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ sz)
    (Nat.pow_le_pow_left (Nat.pow_le_pow_left e 2) 9))
  rw [←Nat.pow_mul _ 2 9,show 2*9=18 by decide,Nat.mul_pow,←Nat.mul_assoc,
     Nat.mul_right_comm _ (n^4),←Nat.pow_mul,←Nat.pow_add,←Nat.pow_mul]
  exact Nat.le_refl _
end ILR.Joint.Fusion
