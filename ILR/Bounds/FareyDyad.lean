import ILR.Bounds.FareyBudget
import ILR.Bounds.TailDyad
/-! Same logarithmic comparison scale as the unrestricted tail theorem:
the additional one-port, one-entry restriction still admits delta. -/
namespace ILR.Joint.Previsit.Reset
open Free Spectrum
open Bridge (Slot red blue shade_len mstep lcmList list_spec list_pos slots slots_len
  front front_zero front_bound aligned_prefix residual color_step front_step)
open Direct (addR addL scaleR scaleL)
variable {a b c d i j k l n m x y r s t p q z h Y : Nat} {A B : Row} {L : List Nat}

variable {S P : List Nat} {u v : Nat × Nat} {K : Nat}

open Bridge (Fee Tiny absolute present square cube cubeRoot cube_spec
  heavy_light big_cost reduce_row absolute_bound overhead_power row_payment count_large largeRow)
open Direct (heavyFee toll wages costH bits mulbits)
variable {C E : Row} {F D : Nat}

open Tail.Thin (raise)
open Kink.Thin (x_pos y_pos axis)

variable {j₀ : Nat}

open Direct (Scale powUp changePow doublePow radius threshold)
open Tail.Thin (stop delta)

def tries (a : Nat) := 2^(2*a-17)

theorem ready (h : Scale n a b) : Budget n (stop a) := by
  have l := h.room
  obtain ⟨x,_,y⟩ := Tail.Thin.stop_range h
  have z : 160*stop a≤n := Nat.le_trans
    (changePow (mulbits (by decide : 160≤2^8) (Nat.le_refl (2^(4*a+4)))) (by omega)) h.size
  refine ⟨x,z,y,h.square_le,?_⟩
  have u : n/(2*stop a)+1≤2^(2*a+1) := by
    apply (Nat.div_lt_iff_lt_mul (Nat.mul_pos (by decide : 0<2) (Nat.pow_pos (by decide : 0<2)))).mpr
    rw [show 2*2^(4*a+4)=2^1*2^(4*a+4) by simp,←Nat.pow_add,←Nat.pow_add]
    exact Nat.lt_of_lt_of_le h.bound (powUp (by omega))
  have g : 2*(n/(2*stop a))+6 ≤ 2^(2*a+3) := by
    have m : 2≤2^(2*a+1) := powUp (i:=1) (by omega)
    rw [show 2*a+3=(2*a+1)+2 by omega,Nat.pow_add];omega
  rw [stop,show 4=2^2 by decide,←Nat.pow_add]
  exact changePow (mulbits h.bits_le g) (by omega)

theorem safe (h : Scale n a b) :
    2*((tries a+1)*(2*(1000*stop a)))+1000*stop a≤n := by
  have l := h.room
  have z : 2≤tries a := powUp (i:=1) (by omega)
  have m : 8*(tries a*(1000*stop a))≤n := by
    apply Nat.le_trans (mulbits (Nat.le_refl (2^3))
      (mulbits (Nat.le_refl (2^(2*a-17))) (mulbits (by decide : 1000≤2^10)
        (Nat.le_refl (2^(4*a+4))))))
    exact Nat.le_trans (powUp (by omega)) h.size
  have v := Nat.mul_le_mul_right (1000*stop a) z
  rw [Nat.mul_left_comm (tries a+1) 2,Nat.add_mul (tries a) 1,Nat.one_mul]
  omega

theorem radiusSmall (h : Scale n a b) : radius n (tries a)≤2^(4*a+4*b+24) := by
  have l := h.room
  have q := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    (Nat.lt_of_le_of_lt h.size (Nat.lt_log2_self (n:=n)))
  have p : 2≤b := by
    by_cases e : b≤1
    · have v := changePow h.bits_le (show 4*b≤4 by omega)
      unfold bits at v;omega
    omega
  have target : 5*(width n*n) ≤ 2^(4*a+4*b+23)*tries a := by
    rw [tries,←Nat.pow_add]
    exact changePow (mulbits (by decide : 5≤2^3) (mulbits h.width_le (Nat.le_of_lt h.bound)))
      (by omega)
  have g := Nat.le_of_mul_le_mul_right
    (Nat.le_trans (Nat.div_mul_le_self _ (tries a)) target)
    (show 0<tries a from Nat.pow_pos (by decide))
  exact doublePow g (Nat.pow_pos (by decide))

theorem lossSmall (h : Scale n a b) : loss n (stop a) (tries a)≤delta a b := by
  have v : bits n*(80556*stop a)≤2^(4*a+4*b+23) :=
    changePow (mulbits h.bits_le (mulbits (by decide : 80556≤2^17)
      (Nat.le_refl (2^(4*a+4))))) (by omega)
  exact doublePow (doublePow v v) (radiusSmall h)

theorem dyad (hn : threshold t ≤ n) (top : Cap n K) (hk : 0<K) :
    ∃ e, e*2^t≤n ∧ e^3≤2^87*n^2*(n.log2)^3 ∧ cutValue n≤K*2^e ∧
      (n+1)^(9*square (cubeRoot n)+13) ≤ 2^e := by
  obtain ⟨a,b,h,w⟩ := Direct.choose hn
  have f := compare top (ready h) hk (safe h) (Nat.pow_pos (by decide))
  have lim : delta a b*2^t≤n := by
    rw [delta,←Nat.pow_add]
    exact Nat.le_trans (powUp (by omega)) h.size
  exact ⟨_,lim,Tail.Thin.sharp h,Nat.le_trans f (Nat.mul_le_mul_left _ (powUp (lossSmall h))),
    Tail.Thin.up h⟩

end ILR.Joint.Previsit.Reset
