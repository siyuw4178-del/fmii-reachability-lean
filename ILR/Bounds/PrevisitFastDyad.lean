import ILR.Bounds.PrevisitFastBudget
import ILR.Bounds.OrbitDyad
namespace ILR.Joint.Previsit
open Free Spectrum
open Bridge (lcmList list_spec list_pos Fee Tiny absolute present square cube cubeRoot cube_spec
  heavy_light big_cost reduce_row absolute_bound overhead_power)
variable {a b c d i j k l n m x y r s t p q z h Y K : Nat} {A B C D : Row} {L S : List Nat}
  {u v : Nat × Nat}


namespace Fast

open Direct (Scale mulbits powUp changePow doublePow costH costS radius threshold)

def cutoff (a b : Nat) := 2^(5*a+b)
def copies (a b : Nat) := 2^(a-b-35)
def error (a b : Nat) := 2^(5*a+3*b+49)

theorem rent_bound (h : Scale n a b) (w : b+35≤a) :
    2*((copies a b+1)*(2*rent (cutoff a b)))+rent (cutoff a b)≤n := by
  have l : 0<copies a b := Nat.pow_pos (by decide)
  have u : 16*(copies a b*rent (cutoff a b)) ≤ n := by
    rw [copies,rent,cutoff,show 16=2^4 by decide,←Nat.pow_add,←Nat.pow_add,←Nat.pow_add]
    exact Nat.le_trans (powUp (by omega)) h.size
  have t := Nat.le_mul_of_pos_left (rent (cutoff a b)) l
  rw [Nat.mul_left_comm (copies a b+1) 2,Nat.add_mul (copies a b) 1,Nat.one_mul]
  omega

theorem count_le (h : Scale n a b) (w : b≤a) :
    n/cutoff a b+1≤2^(a-b+6) := by
  apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0<2))).mpr
  rw [←Nat.pow_add]
  exact Nat.lt_of_lt_of_le h.bound (powUp (by omega))

theorem radius_le (h : Scale n a b) (w : b+35≤a) :
    radius n (copies a b)≤2^(5*a+3*b+47) := by
  have target : 5*(width n*n) ≤ 2^(5*a+3*b+46)*copies a b := by
    rw [copies,←Nat.pow_add]
    exact changePow (mulbits (by decide : 5≤2^3) (mulbits h.width_le (Nat.le_of_lt h.bound)))
      (by omega)
  have g := Nat.le_of_mul_le_mul_right
    (Nat.le_trans (Nat.div_mul_le_self _ (copies a b)) target)
    (show 0<copies a b from Nat.pow_pos (by decide))
  exact doublePow g (Nat.pow_pos (by decide))

theorem loss_le (h : Scale n a b) (w : b+35≤a) :
    loss n (cutoff a b) (copies a b)≤error a b := by
  have v : costH n (n/cutoff a b) (cubeRoot n)≤2^(5*a+3*b+47) := by
    apply changePow (mulbits h.bits_le
      (mulbits (mulbits (Nat.le_refl (2^2)) (count_le h (by omega))) h.square_le))
    omega
  have z : costS n (cutoff a b) (cubeRoot n)≤2^(5*a+3*b+46) := by
    apply doublePow
    · exact changePow (mulbits h.bits_le (mulbits (Nat.le_refl (2^2)) h.square_le)) (by omega)
    exact changePow (mulbits (mulbits (by decide : 3≤2^2) (Nat.le_refl (2^(5*a+b))))
      (by decide : 3≤2^2)) (by omega)
  exact doublePow (doublePow v v)
    (doublePow (doublePow z z) (radius_le h w))

theorem upper (h : Scale n a b) (w : b≤a) :
    (n+1)^(9*square (cubeRoot n)+13) ≤ 2^error a b := by
  apply Nat.le_trans (Direct.toll _ _) (powUp _)
  have t : 9*square (cubeRoot n)+13 ≤ 2^(4*a+9) := by
    have u : 9*square (cubeRoot n)≤2^(4*a+8) :=
      changePow (mulbits (by decide : 9≤2^4) h.square_le) (by omega)
    exact doublePow u (changePow (by decide : 13≤2^4) (by omega))
  exact changePow (mulbits h.bits_le t) (by omega)

set_option exponentiation.threshold 1024 in
theorem sharp (h : Scale n a b) : error a b ^ 12≤2^624*n^10*(n.log2)^9 := by
  apply Nat.le_trans _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.size 10))
    (Nat.pow_le_pow_left h.prec 9))
  rw [error,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_add,←Nat.pow_add]
  exact powUp (by omega)

set_option exponentiation.threshold 1024 in
theorem dyad (hn : threshold (t+26) ≤ n) (top : Cap n K) (hk : 0<K) :
    ∃ e, e*2^t≤n ∧ e^12≤2^624*n^10*(n.log2)^9 ∧ cutValue n≤K*2^e ∧
      (n+1)^(9*square (cubeRoot n)+13) ≤ 2^e := by
  obtain ⟨a,b,h,w⟩ := Direct.choose hn
  have l := h.large
  have u : b+35≤a := by omega
  have z : 5 ≤ cutoff a b := changePow (by decide : 5≤2^3) (by omega)
  have sq : n≤cutoff a b*cutoff a b := by
    rw [cutoff,←Nat.pow_add]
    exact changePow (Nat.le_of_lt h.bound) (by omega)
  have f := compare top hk (by omega) (rent_bound h u)
    (Nat.pow_pos (by decide)) z sq (changePow h.square_le (by omega))
  have lim : error a b*2^t≤n := by
    rw [error,←Nat.pow_add]
    exact Nat.le_trans (powUp (by omega)) h.size
  exact ⟨_,lim,sharp h,Nat.le_trans f (Nat.mul_le_mul_left _ (powUp (loss_le h u))),
    upper h (by omega)⟩

end Fast
end ILR.Joint.Previsit
