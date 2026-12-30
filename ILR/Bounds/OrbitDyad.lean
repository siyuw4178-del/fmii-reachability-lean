import ILR.Bounds.OrbitLoss

namespace ILR.Joint.Direct
open Free
open Bridge (lcmList list_spec list_pos Fee Tiny absolute present square cube cubeRoot cube_spec
  heavy_light big_cost reduce_row absolute_bound overhead_power)
open Spectrum (Prime)
variable {a b c d i j k l n m x y r s t p q z Y K H0 : Nat} {A B C D' E : Row}
  {f : Nat × Nat → Nat × Nat → Nat}

/-- Dyadic parameters: a≃log₂ n/6, b≃log₂ log₂ n/4.
    A stage property avoids any floating point arithmetic. -/
structure Scale (n a b : Nat) : Prop where
  size : 2^(6*a) ≤ n
  bound : n < 2^(6*a+6)
  prec : 2^(4*(b-1)) ≤ n.log2
  coarse : n.log2 < 2^(4*b)
  room : 5*b+12≤a

theorem powUp {i j : Nat} (h : i≤j) : 2^i≤2^j := Nat.pow_le_pow_right (by decide) h

theorem changePow {X i j : Nat} (g : X≤2^i) (h : i≤j) : X≤2^j := Nat.le_trans g (powUp h)

theorem doublePow {X Y i : Nat} (h : X≤2^i) (g : Y≤2^i) : X+Y≤2^(i+1) := by
  rw [Nat.pow_succ]
  omega

def cutoff (a b : Nat) := 2^(5*a-3*b)
def errorBits (a b : Nat) := 2^(5*a+7*b+23)

theorem cutoff_pos (a b : Nat) : 0<cutoff a b := Nat.pow_pos (by decide)

namespace Scale

variable (h : Scale n a b)
include h

theorem bits_le : bits n≤2^(4*b) := h.coarse

theorem width_le : width n ≤ 2^(2*b) := by
  apply Nat.le_of_not_lt
  intro g
  have t : 2^(2*b) ≤ root n.log2 := Nat.le_of_lt_succ g
  have u := Nat.le_trans (Nat.mul_le_mul t t) (root_spec n.log2).1
  rw [← Nat.pow_add, show 2*b+2*b=4*b by omega] at u
  exact Nat.not_le_of_lt h.coarse u

theorem square_le : square (cubeRoot n) ≤ 2^(4*a+4) := by
  have g : cubeRoot n+1≤2^(2*a+2) := by
    apply Nat.le_of_not_lt
    intro t
    have l := Nat.le_of_lt_succ t
    have u := Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul l l) l) (cube_spec n).1
    rw [← Nat.pow_add, ← Nat.pow_add,show 2*a+2+(2*a+2)+(2*a+2)=6*a+6 by omega] at u
    exact Nat.not_le_of_lt h.bound u
  exact changePow (mulbits g g) (by omega)

theorem count_le : n/cutoff a b+1≤2^(a+3*b+6) := by
  apply (Nat.div_lt_iff_lt_mul (cutoff_pos a b)).mpr
  rw [cutoff, ← Nat.pow_add]
  have := h.room
  exact Nat.lt_of_lt_of_le h.bound (powUp (by omega))

theorem mask_le : maskCount n≤2^(4*b+3) := by
  rw [maskCount, Nat.pow_add _ (4*b)]
  have u := h.bits_le
  have g : 0<bits n := Nat.succ_pos _
  omega

theorem extra_le : extra n (cutoff a b)≤2^(5*a+5*b+8) := by
  have m := changePow (mulbits h.mask_le h.mask_le) (show 4*b+3+(4*b+3)≤8*b+6 by omega)
  have f := doublePow m (changePow (by decide : 3≤2^2) (by omega))
  have t := mulbits (Nat.le_refl (2^1)) (Nat.le_refl (cutoff a b))
  have := h.room
  unfold cutoff at t
  exact changePow (mulbits f t) (by omega)

theorem safe : 10*extra n (cutoff a b)≤n :=
  Nat.le_trans (mulbits (by decide : 10≤2^4) h.extra_le)
    (Nat.le_trans (powUp (by have := h.room;omega)) h.size)

theorem many : 2^(a-5*b-11) ≤ copies n (cutoff a b) := by
  have hz := cutoff_pos a b
  have g : 0<extra n (cutoff a b) := Nat.mul_pos (by omega) (by omega)
  apply (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide : 0<8) g)).mpr
  exact Nat.le_trans (mulbits (Nat.le_refl _) (mulbits (Nat.le_refl (2^3)) h.extra_le))
    (Nat.le_trans (powUp (by have := h.room;omega)) h.size)

theorem radius_le : radius n (copies n (cutoff a b))≤2^(5*a+7*b+21) := by
  let r := copies n (cutoff a b)
  have u : 5*(width n*n) ≤ 2^(5*a+7*b+20)*r := by
    apply Nat.le_trans _ (Nat.mul_le_mul_left _ h.many)
    rw [← Nat.pow_add]
    exact changePow (mulbits (by decide : 5≤2^3) (mulbits h.width_le (Nat.le_of_lt h.bound)))
      (by have := h.room;omega)
  have main := Nat.le_of_mul_le_mul_right (Nat.le_trans (Nat.div_mul_le_self _ r) u)
    (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) h.many)
  exact doublePow main (Nat.pow_pos (by decide))

theorem heavy_le : costH n (n/cutoff a b) (cubeRoot n)≤2^(5*a+7*b+12) := by
  apply changePow (mulbits h.bits_le (mulbits (mulbits (Nat.le_refl (2^2)) h.count_le) h.square_le))
  omega

theorem small_le : costS n (cutoff a b) (cubeRoot n)≤2^(5*a+7*b+7) := by
  have v : bits n*(4*square (cubeRoot n))≤2^(5*a+7*b+6) :=
    changePow (mulbits h.bits_le (mulbits (Nat.le_refl (2^2)) h.square_le)) (by omega)
  have u : 3*cutoff a b*3≤2^(5*a+7*b+6) :=
    changePow (mulbits (mulbits (by decide : 3≤2^2) (Nat.le_refl (2^(5*a-3*b)))) (by decide : 3≤2^2))
      (by omega)
  exact doublePow v u

theorem loss_le : loss n (cutoff a b)≤errorBits a b := by
  have v : costH n (n/cutoff a b) (cubeRoot n)≤2^(5*a+7*b+21) :=
    changePow h.heavy_le (by omega)
  have g := doublePow h.small_le h.small_le
  exact doublePow (doublePow v v) (doublePow (changePow g (by omega)) h.radius_le)

theorem upper :
    (n+1)^(9*square (cubeRoot n)+13) ≤ 2^errorBits a b := by
  apply Nat.le_trans (toll _ _) (powUp _)
  have t : 9*square (cubeRoot n)+13 ≤ 2^(4*a+9) := by
    have u : 9*square (cubeRoot n)≤2^(4*a+8) :=
      changePow (mulbits (by decide : 9≤2^4) h.square_le) (by omega)
    exact doublePow u (changePow (by decide : 13≤2^4) (by omega))
  exact changePow (mulbits h.bits_le t) (by omega)

theorem large : 36 ≤ n :=
  Nat.le_trans (changePow (by decide : 36≤2^6) (by have := h.room;omega)) h.size

theorem sublinear (small : 7*b+23+t≤a) : errorBits a b*2^t≤n := by
  rw [errorBits,←Nat.pow_add]
  exact Nat.le_trans (powUp (by omega)) h.size

set_option exponentiation.threshold 512 in
theorem sharp : errorBits a b^12≤2^360*n^10*(n.log2)^21 := by
  apply Nat.le_trans _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.size 10))
    (Nat.pow_le_pow_left h.prec 21))
  rw [errorBits,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_add,←Nat.pow_add]
  exact powUp (by omega)

end Scale

/-- Exponential lower bound on the bit length dominates the logarithmic
    budget overhead; b≥4 is deliberately far from optimal. -/
theorem exp_room (hb : 4≤b) : 128*b ≤ 2^(4*(b-1)) := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases h : b<4
    · have : b=3 := by omega
      subst b;decide
    have u := ih (by omega)
    rw [show 4*(b+1-1)=4*(b-1)+4 by omega,Nat.pow_add]
    omega

def threshold (t : Nat) := 2^(2^(4*(3+t)))

theorem choose (hn : threshold t ≤ n) : ∃ a b, Scale n a b ∧ 7*b+23+t≤a := by
  have t0 : 0<n := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hn
  have ht := (Nat.le_log2 (show n≠0 by omega)).mpr hn
  have t1 : 0<n.log2 := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) ht
  have hit := (Nat.le_log2 (show n.log2≠0 by omega)).mpr ht
  let a := n.log2/6
  let b := n.log2.log2/4+1
  have hb : 4+t≤b := by unfold b;omega
  have prec : 2^(4*(b-1)) ≤ n.log2 :=
    Nat.le_trans (powUp (by unfold b;omega)) (Nat.log2_self_le (by omega))
  have ub : n.log2 < 2^(4*b) :=
    Nat.lt_of_lt_of_le Nat.lt_log2_self (powUp (by unfold b;omega))
  have g := Nat.le_trans (exp_room (by omega)) prec
  have ha : n.log2≤6*a+5 := by unfold a;omega
  exact ⟨a,b,⟨Nat.le_trans (powUp (by unfold a;omega)) (Nat.log2_self_le (by omega)),
    Nat.lt_of_lt_of_le Nat.lt_log2_self (powUp (by omega)),prec,ub,by omega⟩,by omega⟩

end ILR.Joint.Direct
