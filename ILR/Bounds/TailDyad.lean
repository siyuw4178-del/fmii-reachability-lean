import ILR.Bounds.TailBudget
namespace ILR.Joint.Tail.Thin
open Free
open Bridge (lcmList list_spec list_pos Fee Tiny absolute present square cube cubeRoot cube_spec
  heavy_light big_cost reduce_row absolute_bound overhead_power row_payment count_large largeRow)
open Direct (heavyFee toll wages costH bits mulbits)
open Direct.Thin (dirt gateCount free_up borders line exposure)
open Kink.Thin (normal_length unit normal x_pos y_pos axis)
variable {a b c d i j k l n m x y r s t p q z u v K P Y F D : Nat} {A B C E : Row}


open Direct (Scale powUp changePow doublePow exp_room)

def stop (a : Nat) := 2^(4*a+4)
def delta (a b : Nat) := 2^(4*a+4*b+25)

variable (h : Scale n a b)
include h

theorem stop_range : 128≤stop a ∧ stop a≤n ∧ n*n≤stop a*(stop a*stop a) := by
  have := h.room
  refine ⟨powUp (by omega : 7≤4*a+4),Nat.le_trans (powUp (by omega)) h.size,?_⟩
  apply Nat.le_trans (Nat.mul_le_mul (Nat.le_of_lt h.bound) (Nat.le_of_lt h.bound))
  rw [stop,←Nat.pow_add,←Nat.pow_add,←Nat.pow_add]
  exact powUp (by omega)

theorem overhead_le (big : 10*b≤a) :
    overhead n (stop a) (gateCount n) (cubeRoot n) ≤ delta a b := by
  let P := 2^(4*a+4*b+20)
  have m := changePow (mulbits (Direct.Thin.mask_le h) (Direct.Thin.mask_le h))
    (show 4*b+3+(4*b+3)≤8*b+6 by omega)
  have w : dirt (gateCount n)≤2^(8*b+7) := by
    rw [dirt]
    exact doublePow m (changePow (Nat.le_refl (2^1)) (by omega))
  have v : penalty (gateCount n)≤P :=
    changePow (mulbits (by decide : 3≤2^2) (mulbits w w)) (by omega)
  have g : costH n 0 (cubeRoot n)≤P :=
    changePow (mulbits h.bits_le (mulbits (Nat.le_refl (2^2)) h.square_le)) (by omega)
  have u : 3*stop a≤P :=
    changePow (mulbits (by decide : 3≤2^2) (Nat.le_refl (2^(4*a+4)))) (by omega)
  have q : bits n*(2*(20000*stop a))≤P :=
    changePow (mulbits h.bits_le (mulbits (Nat.le_refl (2^1))
      (mulbits (by decide : 20000≤2^15) (Nat.le_refl (2^(4*a+4)))))) (by omega)
  have cap : delta a b=P*32 := by
    unfold delta P
    rw [show 4*a+4*b+25=4*a+4*b+20+5 by omega,Nat.pow_add]
  rw [cap]
  dsimp only [overhead,taxBits]
  omega

theorem up : (n+1)^(9*square (cubeRoot n)+13) ≤ 2^delta a b := by
  apply Nat.le_trans (toll _ _) (powUp _)
  have t : 9*square (cubeRoot n)+13 ≤ 2^(4*a+9) := by
    have u : 9*square (cubeRoot n)≤2^(4*a+8) :=
      changePow (mulbits (by decide : 9≤2^4) h.square_le) (by omega)
    exact doublePow u (changePow (by decide : 13≤2^4) (by omega))
  exact changePow (mulbits h.bits_le t) (by omega)

theorem sharp : delta a b ^ 3 ≤ 2^87*n^2*n.log2^3 := by
  apply Nat.le_trans _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.size 2))
    (Nat.pow_le_pow_left h.prec 3))
  rw [delta,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_add,←Nat.pow_add]
  exact powUp (by omega)

theorem sub (u : 10*b+t≤a) (v : 4≤b) : delta a b*2^t≤n := by
  rw [delta,←Nat.pow_add]
  exact Nat.le_trans (powUp (by omega)) h.size

end ILR.Joint.Tail.Thin
