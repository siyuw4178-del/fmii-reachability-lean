import ILR.Bounds.SerialClock
import ILR.Bounds.PeelScale
import ILR.Bounds.SuperPay

namespace ILR.Joint.Serial
open Bridge
variable {n L i j k a b r s t N : Nat} {p q w : Fin n} {C : Plan n}
  {u v : Place n} {f g : Phase}
open Free

theorem graph_payment (h : 2≤k) (space : 220*k≤N+26) (l : Nat) :
    ∃ (G : Graph N) (U : Inputs N 1), LocallyReachable G U ∧
      ∀ t, IsReachableIn G U t → cutValue k ≤ t*overhead k l := by
  obtain ⟨A,B,x,y,v,f⟩ := optimal h
  obtain ⟨_,_,sz,pos,pos',dir,z⟩ := v
  let D : Machine := ⟨A,B,x,y,pos,pos',z⟩
  have room : D.book.length≤20*k-4 := by
    have u := book_size (D:=D) dir
    change D.book.length+4≤20*(mass A+mass B) at u;omega
  obtain ⟨P,p,le,g⟩ := recover_clock (by omega : 0<k) l sz (by omega) z
  have low := f _ (Nat.mul_pos (clock_pos z) p) g
  have size : clock A B x y ≤ D.size := by
    have big := D.large
    exact Nat.le_trans (Nat.le_add_right _ 2) (Nat.le_mul_of_pos_left _ (by omega))
  obtain ⟨G,U,e,v⟩ := one_graph (N:=N) room (by omega)
  refine ⟨G,U,e,?_⟩
  intro t a
  have := v _ a
  exact Nat.le_trans low (Nat.mul_le_mul (by omega) le)

set_option exponentiation.threshold 4000 in
theorem same_scale (hn : 216≤N) (p : 0<t)
    (h : Trim.Ceiling ((N-18)/11) t) :
    cutValue N ≤ t^3600 * (N+1)^(101272*square (cubeRoot N)) := by
  let n := (N-18)/11
  have pos : 0<n := by unfold n;omega
  have le : n≤N := by unfold n;omega
  have high := (cube_spec N).2
  have small : N/60≤n/5 := by unfold n;omega
  have z := Trim.compare5 pos (Nat.lt_of_le_of_lt le high) p h
  have w := Nat.le_trans z (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ le) _))
  have r := Nat.le_trans (Trim.change (r:=59) high small)
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left w _))
  rw [Nat.mul_pow,←Nat.pow_mul,Nat.mul_assoc,←Nat.pow_add] at r
  rw [Nat.mul_right_comm 28] at r
  exact Nat.le_trans r (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))

set_option exponentiation.threshold 8000 in
theorem scale_free (hn : 216≤N) (paid : threshold (101272*2) ≤ N)
    (p : 0<t) (h : Trim.Ceiling ((N-18)/11) t) : cutValue N ≤ t^7200 := by
  have z := Trim.thin_cancel 1 (cut_pos N) (same_scale hn p h) (Trim.thin_absorb _ paid)
  rwa [Nat.pow_one] at z

end ILR.Joint.Serial
