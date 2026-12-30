import ILR.Bounds.ReinvestJoint
/-! Combine the same-budget charge with a Landau price only for the
    parallel border of the strip. -/
namespace ILR.Joint.Reinvest
open Free
variable {a b c d i j k l m n p q r s t u v x y z h K Q D R L P : Nat} {A B C E M : Row}
open Bridge (square cube cut_floor cut_pos absolute absolute_bound largeRow big_cost row_charge)
open Kink.Thin (x_pos y_pos axis)
open Direct (bits mulbits powUp changePow doublePow)

variable {G : Graph n}

def edge (n : Nat) := root (n*bits n)
noncomputable def price (n : Nat) := edgeCost n (edge n)*target n

theorem edgeBudget (hn : 4608≤n.log2) (sc : SCCBound G t) : EdgeBudget G t (price n) := by
  have pos : 0<n := by have := Nat.log2_le_self n;omega
  constructor
  · exact Nat.mul_pos (Nat.mul_pos (Nat.pow_pos pos) (period_pos _))
      (Nat.mul_pos (cut_pos _) (Nat.two_pow_pos _))
  intro x y par
  obtain ⟨A,B,M,pk⟩ := make_pack x y (show Closed G (List.finRange n) from
    fun _ _ _ _ => by simp [List.finRange])
  have cost := pk.cost
  rw [List.length_finRange] at cost
  obtain ⟨P,r,s,ac,pay⟩ := joint hn pk.cut cost pk.small
  obtain ⟨T,len,ps,bd⟩ := pick_border sc par (List.finRange n)
  rw [List.length_finRange] at len
  obtain ⟨F,p,le,cm⟩ := charge_edge pos (edge n) T len ps
  refine ⟨F*P,Nat.mul_le_mul le s,pk.edge_pays sc (Nat.mul_pos p r) ?_ ?_ ?_⟩
  · intro u a b cu st
    obtain ⟨a,b,i,j,v,L,cr⟩ := cu
    refine bd _ ?_ u _ _ L ⟨a,b,i,j,v,cr⟩ (by intro w _;simp [List.finRange]) st
    intro w hw
    exact Nat.dvd_trans (cm _ hw) (Nat.dvd_mul_right _ _)
  · intro e mem
    exact Nat.dvd_trans (pay _ mem) (Nat.dvd_mul_left _ _)
  intro a b c d i j
  exact Int.dvd_trans (ac a b c d i j) (Int.ofNat_dvd.mpr (Nat.dvd_mul_left _ _))

theorem limits (hn : 0<n) : bits n≤edge n ∧ root n≤edge n := by
  have l : n≤n*bits n := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  refine ⟨?_,root_mono l⟩
  apply Nat.le_of_not_lt
  intro u
  exact Nat.not_lt_of_le (Nat.le_trans (Nat.mul_le_mul u u)
    (Nat.mul_le_mul_right _ (width_le hn))) (root_spec _).2

theorem fee : edgeCost n (edge n)≤2^(4*edge n) := by
  let J := edge n
  have e : bits n*(n/(J+1))≤J := by
    apply Nat.le_of_lt_succ
    apply Nat.lt_of_mul_lt_mul_right (a:=J+1)
    rw [Nat.mul_assoc]
    have v := Nat.mul_le_mul_left (bits n) (Nat.div_mul_le_self n (J+1))
    rw [Nat.mul_comm (bits n) n] at v
    exact Nat.lt_of_le_of_lt v (root_spec _).2
  have q : n≤2^bits n := Nat.le_of_lt Nat.lt_log2_self
  rw [edgeCost]
  exact Nat.le_trans (mul_pow (lift_pow (raised q _) e) (Binomial.period_le J))
    (powUp (show J+3*J≤4*J by omega))

theorem cap_le (hn : 0<n) : Free.cap n n (price n)≤cutValue n * 2^(13*edge n) := by
  obtain ⟨length,sm⟩ := limits hn
  have ep : 0<edge n := Nat.lt_of_lt_of_le (Nat.succ_pos _) length
  have t := cut_pos n
  have high : price n≤cutValue n * 2^(9*edge n) := by
    rw [price,target,Nat.mul_left_comm]
    apply Nat.mul_le_mul_left
    exact lift_pow (mul_pow fee (Nat.le_refl (2^(5*root n)))) (by omega)
  have b : barrier n n≤cutValue n * 2^(9*edge n) := by
    apply Nat.le_trans _ (Nat.le_mul_of_pos_left _ t)
    exact Nat.le_trans (Bridge.barrier_cost hn)
      (lift_pow (raised (show n+1≤2^bits n from Nat.lt_log2_self) _) (by omega))
  have k : 4*n≤2^(2+edge n) := mul_pow (Nat.le_refl (2^2))
    (lift_pow (show n≤2^bits n from Nat.le_of_lt Nat.lt_log2_self) length)
  have amount : barrier n n + price n ≤ cutValue n * 2^(9*edge n+1) := by
    rw [Nat.pow_succ,←Nat.mul_assoc]
    omega
  apply Nat.le_trans (Nat.mul_le_mul k amount)
  rw [Nat.mul_left_comm,←Nat.pow_add]
  exact Nat.mul_le_mul_left _ (powUp (by omega))

theorem graph_limit (hn : 4608≤n.log2) (G : Graph n) (U : Inputs n m) :
    LocallyReachable G U ↔ IsReachableIn G U (cutValue n*2^(13*root (n*(n.log2+1)))) := by
  have pos : 0<n := by have := Nat.log2_le_self n;omega
  exact ⟨fun h => extend_coverage ((edge_iff (all_scc G) pos (edgeBudget hn (all_scc G)) U).mp h)
    (cap_le pos),fun h => ⟨_,h⟩⟩

end ILR.Joint.Reinvest
