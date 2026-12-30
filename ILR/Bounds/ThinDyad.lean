import ILR.Bounds.ThinBudget

namespace ILR.Joint.Direct.Thin
open Free
open Bridge (lcmList list_spec list_pos Fee Tiny absolute present square cube cubeRoot cube_spec
  heavy_light big_cost reduce_row absolute_bound overhead_power)
open Spectrum (Prime)
variable {a b c d i j k l n m x y r s t p q z Y K H0 : Nat} {A B C D' E : Row}
  {f : Nat × Nat → Nat × Nat → Nat}

def stop (a b : Nat) := 2^(5*a+2*b)
def delta (a b : Nat) := 2^(5*a+2*b+17)

theorem stop_pos (a b : Nat) : 0<stop a b := Nat.pow_pos (by decide)

theorem choose (hn : threshold t ≤ n) : ∃ a b, Scale n a b ∧ 10*b+t≤a ∧ 4≤b := by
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
    Nat.lt_of_lt_of_le Nat.lt_log2_self (powUp (by omega)),prec,ub,by omega⟩,by omega,by omega⟩

variable (h : Scale n a b)
include h

theorem count_le : n/stop a b+1 ≤ 2^(a-2*b+6) := by
  apply (Nat.div_lt_iff_lt_mul (stop_pos a b)).mpr
  rw [stop, ← Nat.pow_add]
  have := h.room
  exact Nat.lt_of_lt_of_le h.bound (powUp (by omega))

theorem mask_le : gateCount n≤2^(4*b+3) := by
  rw [gateCount, Nat.pow_add _ (4*b)]
  have u := h.bits_le
  have g : 0<bits n := Nat.succ_pos _
  omega

theorem overhead_le (big : 10*b≤a) :
    overhead n (stop a b) (gateCount n) (cubeRoot n) (n/stop a b) ≤ delta a b := by
  have m := changePow (mulbits (mask_le h) (mask_le h)) (show 4*b+3+(4*b+3)≤8*b+6 by omega)
  have w : dirt (gateCount n)+1≤2^(8*b+7) :=
    by rw [dirt,Nat.add_assoc];exact doublePow m (changePow (by decide : 3≤2^2) (by omega))
  have v : costH n (dirt (gateCount n)) (cubeRoot n)≤2^(5*a+2*b+13) :=
    changePow (mulbits h.bits_le (mulbits (mulbits (Nat.le_refl (2^2)) w) h.square_le)) (by omega)
  have g : costH n 0 (cubeRoot n)≤2^(5*a+2*b+13) :=
    changePow (mulbits h.bits_le (mulbits (Nat.le_refl (2^2)) h.square_le)) (by omega)
  have u : 3*stop a b*3≤2^(5*a+2*b+12) :=
    changePow (mulbits (mulbits (by decide : 3≤2^2) (Nat.le_refl (2^(5*a+2*b)))) (by decide : 3≤2^2))
      (by omega)
  have v' : bits n*(4*square (cubeRoot n))≤2^(5*a+2*b+12) :=
    changePow (mulbits h.bits_le (mulbits (Nat.le_refl (2^2)) h.square_le)) (by omega)
  have hv : costS n (stop a b) (cubeRoot n)≤2^(5*a+2*b+13) := doublePow v' u
  have hc : costH n (n/stop a b) (cubeRoot n)≤2^(5*a+2*b+13) :=
    changePow (mulbits h.bits_le (mulbits (mulbits (Nat.le_refl (2^2)) (count_le h)) h.square_le))
      (by omega)
  have f := doublePow g hv
  have r := doublePow (changePow v (by omega)) f
  have q := doublePow (changePow hc (by omega)) r
  exact doublePow (changePow hc (by omega)) q

theorem up : (n+1)^(9*square (cubeRoot n)+13) ≤ 2^delta a b := by
  apply Nat.le_trans (toll _ _) (powUp _)
  have t : 9*square (cubeRoot n)+13 ≤ 2^(4*a+9) := by
    have u : 9*square (cubeRoot n)≤2^(4*a+8) :=
      changePow (mulbits (by decide : 9≤2^4) h.square_le) (by omega)
    exact doublePow u (changePow (by decide : 13≤2^4) (by omega))
  exact changePow (mulbits h.bits_le t) (by have := h.room;omega)

theorem sharp : delta a b ^ 6 ≤ 2^114*n^5*n.log2^3 := by
  apply Nat.le_trans _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.size 5))
    (Nat.pow_le_pow_left h.prec 3))
  rw [delta,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_add,←Nat.pow_add]
  exact powUp (by omega)

theorem sub (u : 10*b+t≤a) (v : 4≤b) : delta a b*2^t≤n := by
  rw [delta,←Nat.pow_add]
  exact Nat.le_trans (powUp (by omega)) h.size

end ILR.Joint.Direct.Thin
