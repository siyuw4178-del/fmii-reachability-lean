import ILR.Bounds.ChargeEndpoints
/-! Polynomial upper ratio on the exact same vertex budget, valid
for EVERY positive n. Constants are deliberately loose. -/
namespace ILR.Joint.Charge
open Free Reinvest Fusion
variable {a b c d i j k l m n p q r s t x y z h K Q D R L P : Nat}
  {U V U' V' X Y Z : List Nat} {A B C E M A' B' M' : Row} {G : Graph n} {u v w : Fin n} {S S' T : List (Fin n)}
open Bridge (square cube cut_floor cut_pos absolute absolute_bound largeRow big_cost row_charge)
open Kink.Thin (x_pos y_pos axis)
open Direct (bits mulbits powUp changePow doublePow)



def scale : Nat := 3200000

theorem exp_cost (n : Nat) : extra n≤2^(3194880*bits n) := by
  have l : n≤2^bits n := Nat.le_of_lt Nat.lt_log2_self
  have g := mul_pow (Nat.le_refl (2^1)) l
  have e := mul_pow (raised (mul_pow g g) quota) (Binomial.period_le 16384)
  exact lift_pow e (by unfold bits quota;omega)

theorem cap_cost (hn : 0<n) :
    Free.cap n n (ceiling n)≤cutValue n*2^(bits n*scale) := by
  have l : n+1≤2^bits n := Nat.lt_log2_self
  have m : n≤2^bits n := Nat.le_of_lt Nat.lt_log2_self
  have c : ceiling n≤cutValue n * 2^(3194890*bits n) := by
    rw [ceiling,floorCost,Nat.mul_left_comm n (cutValue n),Nat.mul_left_comm 60,Nat.mul_left_comm n]
    apply Nat.mul_le_mul_left
    exact lift_pow (mul_pow m (mul_pow (by decide : 60≤2^6) (mul_pow m (exp_cost n))))
      (by unfold bits;omega)
  have q : barrier n n≤cutValue n * 2^(3194890*bits n) := by
    apply Nat.le_trans _ (Nat.le_mul_of_pos_left _ (cut_pos _))
    exact Nat.le_trans (Bridge.barrier_cost hn) (lift_pow (raised l _) (by omega))
  have both : barrier n n + ceiling n ≤ cutValue n * 2^(3194890*bits n+1) := by
    rw [Nat.pow_succ,←Nat.mul_assoc];omega
  apply Nat.le_trans (Nat.mul_le_mul (mul_pow (Nat.le_refl (2^2)) m) both)
  rw [Nat.mul_left_comm,←Nat.pow_add]
  exact Nat.mul_le_mul_left _ (powUp (by unfold bits scale;omega))

theorem polynomial (hn : 0<n) : 2^(bits n*scale)≤(2*n)^scale := by
  rw [Nat.pow_mul]
  apply Nat.pow_le_pow_left
  rw [bits,Nat.pow_succ,Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.log2_self_le (Nat.ne_of_gt hn))

theorem graph_limit (hn : 0<n) (G : Graph n) (U : Inputs n m) :
    LocallyReachable G U ↔ IsReachableIn G U (cutValue n*2^(bits n*scale)) := by
  exact ⟨fun h => extend_coverage (Surgery.bound (Free.cap_pos hn (ceiling_pos hn))
    (fun _ => compress hn G _) h) (cap_cost hn),fun h => ⟨_,h⟩⟩

end ILR.Joint.Charge
