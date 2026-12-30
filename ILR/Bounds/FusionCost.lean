import ILR.Bounds.FusionDyad
/-! The pure rows pay their exact cost; the mixed list is permitted
150 percent of the unused mass. -/
namespace ILR.Joint.Fusion
open Free Reinvest
variable {a b c d i j k l m n p q r s t x y z h K Q D R L P : Nat}
  {A B C E M A' B' M' : Row} {G : Graph n} {u v w : Fin n} {S S' T : List (Fin n)}
open Bridge (square cube cut_floor cut_pos absolute absolute_bound largeRow big_cost row_charge)
open Kink.Thin (x_pos y_pos axis)
open Direct (bits mulbits powUp changePow doublePow)


theorem blend (hn : 0<n) (hx : 0<x) (xy : x≤y) (pk : 0<K) (side : Side x y A B)
    (w : 3*(mass A+mass B)+2*weight M≤3*n) (ok : Proper M) (spare : 6*bill (mark x y) K≤weight M) :
    JointPay A B M (cutValue n * tax (2*n) K) := by
  obtain ⟨E,c,g⟩ := palette hx xy K
  obtain ⟨C,F,k,l,v,p,q,f,h⟩ := process g ok (by omega : weight M≤2*n)
  have r : Side x y (A++C) (B++E) := by
    constructor
    · intro a i;exact (List.mem_append.mp i).elim (side.1 _) (v _)
    intro a i;exact (List.mem_append.mp i).elim (side.2 _) (g.1 _)
  have sz : mass (A++C)+mass (B++E)≤n := by rw [mass_append,mass_append];omega
  obtain ⟨P,pos,le,dv⟩ := (cut_spec n).1 x y _ _ sz r
  have z : k≤2*n/K := (Nat.le_div_iff_mul_le pk).mpr (by omega)
  refine ⟨P*(F*period 4096),Nat.mul_pos pos (Nat.mul_pos p (period_pos _)),
    Nat.mul_le_mul le (Nat.mul_le_mul_right _ (Nat.le_trans q
      (Nat.pow_le_pow_right (Nat.mul_pos (by omega) (by omega)) z))),?_,h _ ?_⟩
  · intro a b c d i j
    exact Int.dvd_trans (dv _ _ _ _ (List.mem_append.mpr (.inl i)) (List.mem_append.mpr (.inl j)))
      (Int.ofNat_dvd.mpr (Nat.dvd_mul_right _ _))
  intro a b c d i j
  exact dv _ _ _ _ (List.mem_append.mpr (.inr i)) (List.mem_append.mpr (.inr j))

theorem brief (side : Side x y A B)
    (w : 3*(mass A+mass B)+2*weight M≤3*n) (ok : Proper M) (hw : weight M≤L) (lp : 0<L) (k : Nat) :
    JointPay A B M (cutValue n * mixCost L k) := by
  obtain ⟨P,p,le,ac⟩ := (cut_spec n).1 _ _ _ _ (by omega : mass A+mass B≤n) side
  obtain ⟨N,q,r,s⟩ := charge_mix lp k hw ok
  exact ⟨P*N,Nat.mul_pos p q,Nat.mul_le_mul le r,
    fun _ _ _ _ i j => Int.dvd_trans (ac _ _ _ _ i j) (Int.ofNat_dvd.mpr (Nat.dvd_mul_right _ _)),
    fun _ i => Nat.dvd_trans (s _ i) (Nat.dvd_mul_left _ _)⟩


namespace Band
variable (g : Band n a b)
include g
theorem facing (hx : 0<x) (xy : x≤y) (side : Side x y A B)
    (w : 3*(mass A+mass B)+2*weight M≤3*n) (ok : Proper M) : JointPay A B M (price n a b) := by
  by_cases s : weight M≤ample a b
  · exact (brief side w ok s (Nat.two_pow_pos _) (radix a b)).raise (Nat.mul_le_mul_left _ g.smallPaid)
  by_cases z : mark x y≤axisMax a b
  · exact (blend g.pos hx xy (K:=share a) (Nat.two_pow_pos _) side w ok
      (Nat.le_trans (g.roomPay z) (by omega))).raise (Nat.mul_le_mul_left _ g.largePaid)
  obtain ⟨hj,r⟩ := g.axLimits
  exact (extreme (show 0<2*n by have := g.pos;omega) hx side (by omega) ok hj (Nat.lt_of_not_ge z) r).raise
    (Nat.le_trans g.axisPaid (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)))

theorem together (side : Side x y A B) (w : 3*(mass A+mass B)+2*weight M≤3*n)
    (ok : Proper M) : JointPay A B M (price n a b) := by
  by_cases e : A=[] ∨ B=[]
  · exact vacuous (g.facing (by decide : 0<1) (Nat.le_refl _) (by simp [Side] : Side 1 1 [] [])
      (by simp [mass]; omega) ok) e
  obtain ⟨_,_,i⟩ := Bridge.present (show A≠[] from fun s => e (.inl s))
  obtain ⟨_,_,j⟩ := Bridge.present (show B≠[] from fun s => e (.inr s))
  rcases Nat.le_total x y with l|l
  · exact g.facing (x_pos (side.2 _ j)) l side w ok
  exact flip (g.facing (y_pos (side.1 _ i)) l (Tail.Thin.side_swap side)
    (by rw [Tail.Thin.swap_mass,Tail.Thin.swap_mass];omega) ok)

theorem bare (c : weight M≤2*n) (ok : Proper M) :
    ∃P,0<P ∧ P≤cutValue n ∧ ∀w∈M,w.2∣P := by
  obtain ⟨hj,r⟩ := g.axLimits
  have h : axisMax a b < mark 1 (axisMax a b) := by simp [mark]
  obtain ⟨P,p,l,_,m⟩ := extreme (show 0<2*n by have := g.pos;omega) (by decide : 0<1)
    (by simp [Side] : Side 1 (axisMax a b) [] []) (by simpa [mass]) ok hj h r
  exact ⟨P,p,Nat.le_trans l g.axisPaid,m⟩

end Band
end ILR.Joint.Fusion
