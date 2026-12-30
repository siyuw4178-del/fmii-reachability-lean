import ILR.Bounds.ChargeBook
/-! A denominator palette of LINEAR total cost. Choose a multiplier
so that the demand lies at the size scale rather than its own scale. -/
namespace ILR.Joint.Charge
open Free Reinvest Fusion
variable {a b c d i j k l m n p q r s t x y z h K Q D R L P : Nat}
  {U V U' V' X Y Z : List Nat} {A B C E M A' B' M' : Row} {G : Graph n} {u v w : Fin n} {S S' T : List (Fin n)}
open Bridge (square cube cut_floor cut_pos absolute absolute_bound largeRow big_cost row_charge)
open Kink.Thin (x_pos y_pos axis)
open Direct (bits mulbits powUp changePow doublePow)



theorem broad (hx : 0<x) (xy : x≤y) (hr : 64≤r) (lo : r*r≤D)
    (hi : D<4*(r*r)) (near : mark x y≤12*r) :
    ∃a b t, t≤1024 ∧ mark x y≤32*r-t ∧ orient x y (32*r-t) a b D r := by
  let a := D/(32*r)+1
  have u := Nat.div_add_mod D (32*r)
  have v := Nat.mod_lt D (by omega : 0<32*r)
  have ap : 0<a := Nat.succ_pos _
  have g : a*(32*r)=32*r*(D/(32*r))+32*r := by rw [Nat.mul_comm];simp [a,Nat.mul_succ]
  have s : 4*a≤r := by
    have h := (Nat.div_lt_iff_lt_mul (by omega : 0<32*r)).mpr
      (show D < r/4*(32*r) by
        have l := Nat.mul_le_mul_right r (show r≤8*(r/4) by omega)
        rw [Nat.mul_assoc] at l
        rw [Nat.mul_left_comm];omega)
    unfold a;omega
  have l : r≤32*a := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<r by omega)
    rw [Nat.mul_comm a (32*r),Nat.mul_assoc 32 r a,Nat.mul_comm r a] at g
    rw [Nat.mul_assoc]
    omega
  let w := a*(32*r)-D
  have wle : w≤1024*a := by unfold w;omega
  let t := w/a
  let b := w%a
  have z : t≤1024 := Nat.le_of_mul_le_mul_right (Nat.le_trans (Nat.div_mul_le_self _ _) wle) ap
  have ba : b<a := Nat.mod_lt w ap
  have line : b*x<a*y := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ba hx)
    (Nat.mul_le_mul_left _ xy)
  have f : mark x y≤32*r-t := by omega
  refine ⟨a,b,t,z,f,device (m:=1) hx f line (by omega) ?_⟩
  have p : a*t+b=w := Nat.div_add_mod _ _
  have m := Nat.mul_le_mul_left a (show t≤32*r by omega)
  have eq : w+D=a*(32*r) := by unfold w;omega
  rw [Nat.mul_sub,Nat.one_mul]
  omega


theorem levelD (r : Nat) (hp : 0<D) (sz : D<4*(r*r)) :
    ∃z, D∣z ∧ r*r≤z ∧ z<4*(r*r) := by
  by_cases h : r*r≤D
  · exact ⟨D,Nat.dvd_refl _,h,sz⟩
  have l := Nat.div_mul_le_self (r*r) D
  have f := Nat.mod_lt (r*r) hp
  have d := Nat.mod_add_div (r*r) D
  rw [Nat.mul_comm D] at d
  exact ⟨(r*r/D+1)*D,Nat.dvd_mul_left _ _,by rw [Nat.succ_mul];omega,by rw [Nat.succ_mul];omega⟩

def Bank (B : Row) (x y K : Nat) :=
  (∀w∈B,0<det x y w.1 w.2) ∧
  (∀D s,128≤s → s≤K → 0<D → D≤s*s → y≤6*x*s →
       ∃a b q,(1,q)∈B ∧ orient x y q a b D s)

theorem bank (hx : 0<x) (xy : x≤y) (K : Nat) :
    ∃ B, mass B≤131072*K ∧ Bank B x y K := by
  induction K using Nat.strongRecOn with
  | ind K ih =>
    by_cases z : K<128 ∨ 6*x*K<y
    · refine ⟨[],by simp [mass],by simp,?_⟩
      intro D s h i _ _ f
      have := Nat.mul_le_mul_left (6*x) i;omega
    let r := K/2+1
    have l : K<2*r := by unfold r;omega
    have m : 64≤r := by unfold r;omega
    have q : mark x y≤12*r := by
      unfold mark
      apply (Nat.div_lt_iff_lt_mul hx).mpr
      rw [Nat.mul_right_comm 12]
      have := Nat.mul_lt_mul_of_pos_left l (show 0<6*x by omega)
      rw [←Nat.mul_assoc,Nat.mul_right_comm 6 x 2,show 6*2=12 by decide] at this
      omega
    obtain ⟨A,p,h⟩ := ih (K/2) (by omega)
    obtain ⟨B,c,v,b⟩ := oneColumn (y:=y) (l:=1025) (R:=32*r)
      (fun t => 32*r-t) hx (by omega) (by intros;dsimp;omega)
    refine ⟨A++B,?_,fun w i => (List.mem_append.mp i).elim (h.1 _ ) (v _),?_⟩
    · rw [mass_append];unfold r at *;omega
    intro D s hs sk dp ds steep
    by_cases e : s≤K/2
    · obtain ⟨i,j,k,u,w⟩ := h.2 D s hs e dp ds steep
      exact ⟨i,j,k,List.mem_append.mpr (.inl u),w⟩
    have sm : r≤s := by unfold r;omega
    have sz : D<4*(r*r) := by
      have := Nat.mul_lt_mul_of_lt_of_lt (by omega : s<2*r) (by omega : s<2*r)
      rw [Nat.mul_assoc,Nat.mul_left_comm r 2,←Nat.mul_assoc 2 2] at this
      omega
    obtain ⟨N,div,lw,up⟩ := levelD r dp sz
    obtain ⟨a,b',t,tl,f,o,u,cc,dv⟩ := broad hx xy m lw up q
    exact ⟨a,b',_,List.mem_append.mpr (.inr (b _ (by omega) f)),o,u,Nat.le_trans cc sm,
      Int.dvd_trans (Int.ofNat_dvd.mpr div) dv⟩
end ILR.Joint.Charge
