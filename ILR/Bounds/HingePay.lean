import ILR.Bounds.HingeDyad
/-! Combine the two palettes on the interior, the short-product payment at
a steep cut, and the external treatment of each extreme direction. -/
namespace ILR.Joint.Hinge
open Free Reinvest Fusion
variable {a b c d i j k l m n p q r s t x y z h K Q D R L P : Nat}
  {A B C E M A' B' M' : Row} {G : Graph n} {u v w : Fin n} {S S' T : List (Fin n)}
open Bridge (square cube cut_floor cut_pos absolute absolute_bound largeRow big_cost row_charge)
open Kink.Thin (x_pos y_pos axis)
open Direct (bits mulbits powUp changePow doublePow)


namespace Fine
variable (g : Fine n a b)
include g

theorem face (hx : 0<x) (xy : x≤y) (side : Side x y A B)
    (w : 3*(mass A+mass B)+2*weight M≤3*n) (ok : Proper M) (rte : Routed x y M) :
    JointPay A B M (totalFee n a b) := by
  by_cases z : mark x y≤axisMax a b
  · by_cases s : weight M≤ample a b
    · by_cases t : weight M≤early a 
      · exact (brief side w ok t (Nat.two_pow_pos _) (2^a)).raise (Nat.mul_le_mul_left _ g.earliest)
      by_cases q : mark x y≤palm a b+1
      · exact (adaptive (show 0<ample a b from Nat.two_pow_pos _) s hx xy (K:=palm a b) (Nat.two_pow_pos _) side w ok
          (Nat.le_trans (g.palmBill q) (by omega))).raise (Nat.mul_le_mul_left _ g.palmTax)
      exact (modest side w ok s (Nat.two_pow_pos _) rte (Nat.lt_of_not_ge q) hx).raise (Nat.mul_le_mul_left _ g.straight)
    exact (blend g.pos hx xy (K:=wide a) (Nat.two_pow_pos _) side w ok
       (Nat.le_trans (g.wideBill z) (by omega))).raise (Nat.mul_le_mul_left _ g.wideTax)
  obtain ⟨hj,hf⟩ := g.axLimits
  exact (extreme (show 0<2*n by have := g.pos;omega) hx side (by omega) ok hj (Nat.lt_of_not_ge z) hf).raise
    (Nat.le_trans g.axisPaid (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)))

theorem together2 (side : Side x y A B) (w : 3*(mass A+mass B)+2*weight M≤3*n)
    (ok : Proper M) (rte : Routed x y M) (e : ¬(A=[] ∨ B=[])) : JointPay A B M (totalFee n a b) := by
  obtain ⟨_,_,i⟩ := Bridge.present (show A≠[] from fun s => e (.inl s))
  obtain ⟨_,_,j⟩ := Bridge.present (show B≠[] from fun s => e (.inr s))
  rcases Nat.le_total x y with l|l
  · exact g.face (x_pos (side.2 _ j)) l side w ok rte
  exact flip (g.face (y_pos (side.1 _ i)) l (Tail.Thin.side_swap side)
    (by rw [Tail.Thin.swap_mass,Tail.Thin.swap_mass];omega) ok rte.flip)

end Fine

noncomputable def finalFee (n a b : Nat) := 60*(n*totalFee n a b)

namespace Fine
variable (g : Fine n a b)
include g

theorem pay (par : ParallelAt G D x y) (pk : Book G (List.finRange n) n D x y A B M) :
    ∃P, P≤finalFee n a b ∧ EdgePaid G n D P x y := by
  have c := pk.budget
  rw [List.length_finRange] at c
  have pos := g.pos
  have sc := all_scc G
  by_cases e : A=[] ∨ B=[]
  · obtain ⟨X,lx,hx,kx⟩ := carry (A++B) (by
      intro v i
      rcases List.mem_append.mp i with i|i
      · exact (strict_length (pk.cut.1 _ i)).1
      exact (strict_length (pk.cut.2 _ i)).2)
    rw [mass_append] at lx
    obtain ⟨P,p,v,dv⟩ := g.toBand.bare (show weight (M++X)≤2*n by rw [weight_add];omega)
      (fun _ m => (List.mem_append.mp m).elim (pk.small _) (hx _))
    have le : P≤n*totalFee n a b := Nat.le_trans v (Nat.le_trans
      (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)) (Nat.le_mul_of_pos_left _ pos))
    refine ⟨60*P,Nat.mul_le_mul_left _ le,pk.toLedger.pays sc (Nat.mul_pos (by decide) p)
      ⟨Nat.dvd_mul_right _ _,?_,?_⟩ ?_⟩
    · intro w i;exact Nat.dvd_trans (dv w (List.mem_append.mpr (.inl i))) (Nat.dvd_mul_left _ _)
    · intro i j mem _ _
      have w := dv _ (List.mem_append.mpr (.inr (kx (i,j) (List.mem_append.mpr mem))))
      exact Nat.dvd_trans w (Nat.dvd_mul_left _ _)
    intro i j r s m l
    exact False.elim (e.elim (fun eq => List.not_mem_nil (eq ▸ m : (i,j)∈([]:Row)))
      (fun eq => List.not_mem_nil (eq ▸ l : (r,s)∈([]:Row))))
  obtain ⟨P,p,v,ac,dv⟩ := g.together2 pk.cut c pk.small pk.routed e
  obtain ⟨h,z,r,send⟩ := common sc par pos (fun t => e (.inl t)) (fun u => e (.inr u)) ac
  have le : P∣60*(h*P) := Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_mul_left _ _)
  refine ⟨60*(h*P),Nat.mul_le_mul_left _ (Nat.mul_le_mul r v),
    pk.toLedger.pays sc (Nat.mul_pos (by decide) (Nat.mul_pos z p))
      ⟨Nat.dvd_mul_right _ _,fun w i => Nat.dvd_trans (dv w i) le,?_⟩ ?_⟩
  · intro i j m f st;exact Nat.dvd_trans (send i j m f st) (Nat.dvd_mul_left _ _)
  intro i j r s u v
  exact Int.dvd_trans (ac _ _ _ _ u v) (Int.ofNat_dvd.mpr le)

end Fine
end ILR.Joint.Hinge
