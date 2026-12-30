import ILR.Bounds.PrevisitBudget

namespace ILR.Joint.Previsit
open Free Spectrum
open Bridge (lcmList list_spec list_pos Fee Tiny absolute present square cube cubeRoot cube_spec
  heavy_light big_cost reduce_row absolute_bound overhead_power)
variable {a b c d i j k l n m x y r s t p q z h Y K : Nat} {A B C D : Row} {L S : List Nat}
  {u v : Nat × Nat}
open Direct (Scale cutoff cutoff_pos mulbits powUp changePow doublePow maskCount
  costH costS radius copies extra errorBits threshold)


theorem oct (n z : Nat) : toll n z=8*extra n z := by
  unfold toll extra Direct.reserve
  rw [Nat.mul_left_comm 2 8,Nat.mul_left_comm _ 8]

theorem eight (h : Scale n a b) :
    toll n (cutoff a b)≤2^(5*a+5*b+11) := by
  rw [oct]
  exact changePow (mulbits (by decide : 8≤2^3) h.extra_le) (by omega)

theorem pay (h : Scale n a b) (u : 7*b+26≤a) :
    10*toll n (cutoff a b)≤n :=
  Nat.le_trans (mulbits (by decide : 10≤2^4) (eight h))
    (Nat.le_trans (powUp (by omega)) h.size)

theorem gate_le (h : Scale n a b) (u : 7*b+26≤a) :
    Direct.Thin.gateCount n≤cutoff a b := by
  have : Direct.Thin.gateCount n≤2*(maskCount n) := by
    unfold Direct.Thin.gateCount maskCount;omega
  exact Nat.le_trans this (changePow (mulbits (Nat.le_refl (2^1)) h.mask_le) (by omega))

theorem square_le (h : Scale n a b) (u : 7*b+26≤a) :
    square (cubeRoot n)≤cutoff a b := changePow h.square_le (by omega)

theorem many (h : Scale n a b) (u : 7*b+26≤a) :
    2^(a-5*b-14) ≤ copies n (8*cutoff a b) := by
  have hz := cutoff_pos a b
  have g : 0<extra n (8*cutoff a b) := Nat.mul_pos (by omega) (by omega)
  apply (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide : 0<8) g)).mpr
  exact Nat.le_trans (mulbits (Nat.le_refl _) (mulbits (Nat.le_refl (2^3)) (eight h)))
    (Nat.le_trans (powUp (by omega)) h.size)

theorem radius_le (h : Scale n a b) (u : 7*b+26≤a) :
    radius n (copies n (8*cutoff a b))≤2^(5*a+7*b+24) := by
  let r := copies n (8*cutoff a b)
  have y : 5*(width n*n) ≤ 2^(5*a+7*b+23)*r := by
    apply Nat.le_trans _ (Nat.mul_le_mul_left _ (many h u))
    rw [←Nat.pow_add]
    exact changePow (mulbits (by decide : 5≤2^3) (mulbits h.width_le (Nat.le_of_lt h.bound)))
      (by omega)
  have main := Nat.le_of_mul_le_mul_right (Nat.le_trans (Nat.div_mul_le_self _ r) y)
    (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) (many h u))
  exact doublePow main (Nat.pow_pos (by decide))

def error (a b : Nat) := 2^(5*a+7*b+26)

theorem loss_le (h : Scale n a b) (u : 7*b+26≤a) :
    bitsLoss n (cutoff a b)≤error a b := by
  have v : costH n (n/cutoff a b) (cubeRoot n)≤2^(5*a+7*b+24) :=
    changePow h.heavy_le (by omega)
  have g := doublePow h.small_le h.small_le
  exact doublePow (doublePow v v) (doublePow (changePow g (by omega)) (radius_le h u))

set_option exponentiation.threshold 512 in
theorem sharp (h : Scale n a b) : error a b ^ 12≤2^396*n^10*(n.log2)^21 := by
  apply Nat.le_trans _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.size 10))
    (Nat.pow_le_pow_left h.prec 21))
  rw [error,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_add,←Nat.pow_add]
  exact powUp (by omega)

set_option exponentiation.threshold 512 in
theorem dyad (hn : threshold (t+3) ≤ n) (top : Cap n K) (hk : 0<K) :
    ∃ e, e*2^t≤n ∧ e^12≤2^396*n^10*(n.log2)^21 ∧ cutValue n≤K*2^e ∧
      (n+1)^(9*square (cubeRoot n)+13) ≤ 2^e := by
  obtain ⟨a,b,h,w⟩ := Direct.choose hn
  have l := h.large
  have u : 7*b+26≤a := by omega
  have f := compare top hk (cutoff_pos a b) (by omega) (pay h u) (gate_le h u) (square_le h u)
  have z : error a b*2^t≤n := by
    rw [error,←Nat.pow_add]
    exact Nat.le_trans (powUp (by omega)) h.size
  exact ⟨_,z,sharp h,Nat.le_trans f (Nat.mul_le_mul_left _ (powUp (loss_le h u))),
    Nat.le_trans h.upper (powUp (powUp (by omega)))⟩

end ILR.Joint.Previsit
