import ILR.Bounds.ReinvestMerge
import ILR.Bounds.TailRows
import ILR.Bounds.FillSquare
/-! Near an axis, pure crossings and mixed costs together stay
    below the existing exponential floor for C(n). -/
namespace ILR.Joint.Reinvest
open Free
variable {a b c d i j k l m n p q r s t u v x y z h K Q D R L P : Nat} {A B C E M : Row}
open Bridge (square cube cut_floor cut_pos absolute absolute_bound largeRow big_cost row_charge)
open Kink.Thin (x_pos y_pos axis)
open Direct (bits mulbits powUp changePow doublePow)

def charge (r j : Nat) := (4*(r+1)+17)*square j

theorem extreme (hn : 0<n) (hx : 0<x) (side : Side x y A B)
    (w : mass A+mass B+weight M≤n) (ok : Proper M) (hj : n<cube (j+1))
    (sl : q<mark x y) (width : n≤(r+1)*q) :
    JointPay A B M ((n+1)^charge r j) := by
  have all := absolute_bound side (by omega : mass A+mass B≤n)
  obtain ⟨P,p,k,f⟩ := big_cost (f:=fun v u => absolute u v) (A:=B) (B:=A)
    (fun _ i _ g => all _ g _ i) hn (Nat.le_trans (by omega : mass B≤n) width)
      (by omega : mass A≤n) j hj
  obtain ⟨F,u,l,fa⟩ := axis Prod.fst (by omega : mass A≤n)
    (fun _ i => ⟨x_pos (side.1 _ i),Nat.le_add_right _ _⟩) hn hj
  obtain ⟨G,v,t,gb⟩ := axis Prod.snd (by omega : mass B≤n)
    (fun _ i => ⟨y_pos (side.2 _ i),Nat.le_add_left _ _⟩) hn hj
  obtain ⟨N,m,z,e⟩ := charge_mix hn j (by omega : weight M≤n) ok
  have nle := Nat.le_trans z (Nat.le_trans
    (Nat.le_mul_of_pos_left (mixCost n j) (show 0<edgeCost n j from
      Nat.mul_pos (Nat.pow_pos hn) (period_pos _))) (row_charge hn hj))
  refine ⟨P*(F*G)*N,Nat.mul_pos (Nat.mul_pos p (Nat.mul_pos u v)) m,?_,?_,
    fun _ i => Nat.dvd_trans (e _ i) (Nat.dvd_mul_left _ _)⟩
  · apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul k (Nat.mul_le_mul l t)) nle)
    rw [Direct.heavyFee,←Nat.pow_add,←Nat.pow_add,←Nat.pow_add,charge,Nat.add_mul]
    apply Nat.pow_le_pow_right (Nat.succ_pos n)
    omega
  intro a b c d i h
  apply Int.dvd_trans _ (Int.ofNat_dvd.mpr (Nat.dvd_mul_right _ N))
  by_cases z : c=0
  · subst c
    rw [det,Int.ofNat_zero,Int.mul_zero,Int.sub_zero,←Int.ofNat_mul]
    exact Int.ofNat_dvd.mpr (Nat.dvd_trans (Nat.mul_dvd_mul (fa _ i) (gb _ h))
      (Nat.dvd_mul_left _ _))
  have l : q<d := by
    have g : 0<det x y c d := side.2 _ h
    rw [det,←Int.ofNat_mul,←Int.ofNat_mul] at g
    have t := Nat.le_mul_of_pos_right y (show 0<c by omega)
    have b := (Nat.div_lt_iff_lt_mul hx).mpr
      (show y<d*x by rw [Nat.mul_comm];omega)
    unfold mark at sl
    omega
  have dlarge : (c,d)∈largeRow B q := List.mem_filter.mpr ⟨h,decide_eq_true (by dsimp;omega)⟩
  have t : (det a b c d : Int) ∣ (P:Int) := Int.natAbs_dvd_natAbs.mp (f _ dlarge _ i)
  exact Int.dvd_trans t (Int.ofNat_dvd.mpr (Nat.dvd_mul_right _ _))

theorem flip (h : JointPay (Tail.Thin.swap B) (Tail.Thin.swap A) M R) : JointPay A B M R := by
  obtain ⟨P,p,t,f,v⟩ := h
  refine ⟨P,p,t,?_,v⟩
  intro a b c d i j
  rw [←Tail.Thin.swapped]
  exact f _ _ _ _ (Tail.Thin.swap_mem j) (Tail.Thin.swap_mem i)

theorem vacuous (h : JointPay [] [] M R) (null : A=[] ∨ B=[]) : JointPay A B M R := by
  obtain ⟨P,p,t,_,v⟩ := h
  refine ⟨P,p,t,?_,v⟩
  intro a b c d i j
  rcases null with rfl | rfl <;> contradiction

end ILR.Joint.Reinvest
