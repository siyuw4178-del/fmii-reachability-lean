import ILR.Bounds.KinkBudget

namespace ILR.Joint.Kink.Thin
open Free
open Bridge (lcmList list_spec list_pos Fee Tiny absolute present square cube cubeRoot cube_spec
  heavy_light big_cost reduce_row absolute_bound overhead_power row_payment count_large largeRow)
open Direct (heavyFee toll wages costH bits mulbits)
open Direct.Thin (dirt gateCount free_up borders line exposure)
variable {a b c d i j k l n m x y r s t p q z u v K P : Nat} {A B C E : Row}
open Direct (Scale powUp changePow doublePow exp_room)

def stop (a b : Nat) := 2^(4*a+a/2+2*b)
def delta (a b : Nat) := 2^(4*a+a/2+2*b+21)

theorem stop_pos (a b : Nat) : 0<stop a b := Nat.pow_pos (by decide)

variable (h : Scale n a b)
include h

theorem expanded (v : 4≤b) : 20*b≤a := by
  have q := Nat.le_trans (exp_room v) h.prec
  have g : ¬ 6*a+6≤n.log2 :=
    fun l => Nat.not_le_of_lt h.bound ((Nat.le_log2 (by have := h.large;omega)).mp l)
  omega

theorem count_le : n/stop a b+1 ≤ 2^(2*a-a/2-2*b+6) := by
  apply (Nat.div_lt_iff_lt_mul (stop_pos a b)).mpr
  rw [stop, ← Nat.pow_add]
  have := h.room
  exact Nat.lt_of_lt_of_le h.bound (powUp (by omega))

theorem root_le : root n+1≤2^(3*a+3) := by
  apply Nat.le_of_not_lt
  intro t
  have l := Nat.le_of_lt_succ t
  have u := Nat.le_trans (Nat.mul_le_mul l l) (root_spec n).1
  rw [←Nat.pow_add,show 3*a+3+(3*a+3)=6*a+6 by omega] at u
  exact Nat.not_le_of_lt h.bound u

theorem overhead_le (v : 4≤b) :
    overhead n (stop a b) (gateCount n) (cubeRoot n) (root n) ≤ delta a b := by
  have big := expanded h v
  have f : 3*(4*stop a b) ≤ 2^(4*a+a/2+2*b+14) :=
    changePow (mulbits (by decide : 3≤2^2) (mulbits (Nat.le_refl (2^2))
      (Nat.le_refl (2^(4*a+a/2+2*b))))) (by omega)
  have bnd : bits n*(2*(5*(root n+1)*(n/stop a b+1))) ≤ 2^(4*a+a/2+2*b+14) :=
    changePow (mulbits h.bits_le (mulbits (Nat.le_refl (2^1))
      (mulbits (mulbits (by decide : 5≤2^3) (root_le h)) (count_le h)))) (by omega)
  have band : stripBits n (stop a b) (root n) ≤ 2^(4*a+a/2+2*b+15) := doublePow f bnd
  have mask := Direct.Thin.mask_le h
  have m := changePow (mulbits mask mask) (show 4*b+3+(4*b+3)≤8*b+6 by omega)
  have w : dirt (gateCount n)+1≤2^(8*b+7) :=
    by rw [dirt,Nat.add_assoc];exact doublePow m (changePow (by decide : 3≤2^2) (by omega))
  have cap : costH n (dirt (gateCount n)) (cubeRoot n)≤2^(4*a+a/2+2*b+15) :=
    changePow (mulbits h.bits_le (mulbits (mulbits (Nat.le_refl (2^2)) w) h.square_le)) (by omega)
  have g : costH n 0 (cubeRoot n)≤2^(4*a+a/2+2*b+15) :=
    changePow (mulbits h.bits_le (mulbits (Nat.le_refl (2^2)) h.square_le)) (by omega)
  have ten : 10≤2^(4*a+a/2+2*b+15) := changePow (by decide : 10≤2^4) (by omega)
  have r := doublePow g ten
  have z := doublePow r (changePow band (by omega))
  have q := doublePow z (changePow (doublePow g g) (by omega))
  have i := doublePow (changePow g (by omega)) q
  exact changePow (doublePow (changePow cap (by omega)) i) (by omega)

theorem up : (n+1)^(9*square (cubeRoot n)+13) ≤ 2^delta a b := by
  apply Nat.le_trans (toll _ _) (powUp _)
  have t : 9*square (cubeRoot n)+13 ≤ 2^(4*a+9) := by
    have u : 9*square (cubeRoot n)≤2^(4*a+8) :=
      changePow (mulbits (by decide : 9≤2^4) h.square_le) (by omega)
    exact doublePow u (changePow (by decide : 13≤2^4) (by omega))
  exact changePow (mulbits h.bits_le t) (by have := h.room;omega)

theorem sharp : delta a b ^ 4 ≤ 2^92*n^3*n.log2^2 := by
  apply Nat.le_trans _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.size 3))
    (Nat.pow_le_pow_left h.prec 2))
  rw [delta,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_add,←Nat.pow_add]
  exact powUp (by omega)

theorem sub (u : 10*b+t≤a) (v : 4≤b) : delta a b*2^t≤n := by
  rw [delta,←Nat.pow_add]
  exact Nat.le_trans (powUp (by omega)) h.size

end ILR.Joint.Kink.Thin
