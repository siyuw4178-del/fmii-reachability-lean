import ILR.Bounds.TailRamp
namespace ILR.Joint.Tail
open Free Spectrum
open Bridge (Slot red blue shade_len mstep lcmList list_spec list_pos slots slots_len
  front front_zero front_bound aligned_prefix residual color_step ramp front_step)
open Direct (addR addL scaleR scaleL bound afford after_setup)
open Kink (order pay positive cancel order_spec)
variable {a b c d i j k l n m x y r s t p q z g Z Y h D U V : Nat} {A B : Row} {K : Int}


theorem early (h : j<d+c) (e : j-rampR d c z j<d/2) :
    H d c z j ≤ 0 := by
  have u : rampR d c z j ≤ j*c/(d+c) := by
    let r := rampR d c z j
    have k : r ≤ j-d ∨ r≤j*c/(d+c) ∨ r≤j-d/2 := by
      dsimp only [r,rampR];omega
    have := (atom (z:=z) (Nat.le_of_lt h)).2.1
    have := Nat.zero_le (rampR d c z j)
    have := Nat.zero_le (j*c/(d+c))
    dsimp [r] at k
    omega
  have := Nat.le_trans (Nat.mul_le_mul_left (d+c) u) (Nat.mul_div_le (j*c) (d+c))
  rw [hint (Nat.le_of_lt h)];omega

theorem late (h : j<d+c) (e : d/2<j-rampR d c z j)
    (small : H d c z j<d) : c-z≤rampR d c z j := by
  have k : min (c-z) (min (j-d/2) (j*c/(d+c)+2))≤rampR d c z j := by
    dsimp only [rampR];omega
  have p : rampR d c z j < j*c/(d+c)+2 := by
    have v : 0<d+c := by omega
    have r := Nat.mod_lt (j*c) v
    have s := Nat.mod_add_div (j*c) (d+c)
    rw [hint (Nat.le_of_lt h)] at small
    apply Nat.lt_of_not_le
    intro e
    have t := Nat.mul_le_mul_left (d+c) e
    rw [Nat.mul_add,Nat.mul_comm (d+c) 2] at t
    omega
  omega

structure Near (a b c d z D : Nat) : Prop where
  full : det a b c d=(D:Int)
  pos : 0<D
  left : z+1<a
  right : 0<b
  width : 4*((z+3)*b*(d+c))<d*D
  prim : c.gcd d=1
  reach : z≤c
  deep : 2≤d

theorem Near.height (near : Near a b c d z D) : 0<d := by
  have := near.width
  by_cases h : d=0
  · rw [h,Nat.zero_mul] at this;omega
  omega

theorem Near.shrink (near : Near a b c d z D)
    (h : m*D≤(z+3)*(d+c)) : 4*(m*b)<d := by
  apply Nat.lt_of_mul_lt_mul_right (a:=D)
  have k := Nat.mul_le_mul_right b h
  rw [Nat.mul_assoc m,Nat.mul_comm D b,←Nat.mul_assoc m,Nat.mul_assoc (z+3),
    Nat.mul_comm (d+c) b,←Nat.mul_assoc (z+3)] at k
  rw [Nat.mul_assoc]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ k) near.width

theorem Near.clear (near : Near a b c d z D) (j : Nat) (h : j<d+c) :
    ¬(D:Int)∣ (d:Int)-H d c z j := by
  intro bad
  let X := rampR d c z j
  let t := j-X
  have x := (atom (z:=z) (Nat.le_of_lt h)).1
  have T := (atom (z:=z) (Nat.le_of_lt h)).2.2
  change X≤c at x
  change t≤d at T
  have dc := near.height
  have pr := near.prim
  rw [Nat.gcd_comm] at pr
  have pd := near.pos
  have eq : a*d=D+b*c := by
    have := near.full
    rw [det,←Int.ofNat_mul,←Int.ofNat_mul] at this;omega
  have large := near.deep
  have line : H d c z j= (↑(X*d):Int)-↑(t*c) := by
    rw [H,det,←Int.ofNat_mul,←Int.ofNat_mul]
  have bounds := base (z:=z) (Nat.le_of_lt h)
  rcases Int.le_total (d:Int) (H d c z j) with pos|neg
  · have dv := Int.natAbs_dvd_natAbs.mpr bad
    simp only [Int.natAbs_ofNat] at dv
    obtain ⟨m,e⟩ := dv
    rw [Nat.mul_comm D] at e
    have he : H d c z j=d+(↑(m*D):Int) := by omega
    have scale : 4*(m*b)<d := near.shrink (by
      rw [Nat.add_mul];omega)
    have ge : (m*a)*d=m*D+m*b*c := by
      rw [Nat.mul_assoc,eq,Nat.mul_add,←Nat.mul_assoc]
    have w : (d:Int) ∣ (c:Int)*((t:Int)-↑(m*b)) := by
      rw [Int.mul_sub,Int.mul_comm (c:Int) t,Int.mul_comm (c:Int),
        ←Int.ofNat_mul,←Int.ofNat_mul]
      have z : (d:Int) ∣ (↑(X*d):Int)-d-↑((m*a)*d) :=
        Int.dvd_sub (Int.dvd_sub (Int.ofNat_dvd.mpr (Nat.dvd_mul_left _ _))
          (Int.dvd_refl _)) (Int.ofNat_dvd.mpr (Nat.dvd_mul_left _ _))
      rwa [show (↑(t*c):Int)-↑(m*b*c)=↑(X*d)-d-↑((m*a)*d) by omega]
    have k := Int.natAbs_dvd_natAbs.mpr w
    rw [Int.natAbs_mul,Int.natAbs_ofNat,Int.natAbs_ofNat] at k
    have v := cancel pr k
    have tr : t=m*b ∨ m*b=0 ∧ t=d := by
      by_cases g : ((t:Int)-↑(m*b)).natAbs=0
      · omega
      have := Nat.le_of_dvd (by omega) v;omega
    rcases tr with tr|⟨mb,td⟩
    · have y := early h (z:=z) (by change t<d/2;omega)
      omega
    rw [td,Nat.mul_comm d c] at line
    have := Nat.mul_le_mul_right d x;omega
  have dv := Int.natAbs_dvd_natAbs.mpr bad
  simp only [Int.natAbs_ofNat] at dv
  obtain ⟨m,e⟩ := dv
  rw [Nat.mul_comm D] at e
  have he : H d c z j=d-(↑(m*D):Int) := by omega
  have scale : 4*(m*b)<d := near.shrink (by
    rw [Nat.add_mul]
    rw [Nat.succ_mul] at bounds
    omega)
  have ge : (m*a)*d=m*D+m*b*c := by
    rw [Nat.mul_assoc,eq,Nat.mul_add,←Nat.mul_assoc]
  have l : (X+m*a)*d=d+(t+m*b)*c := by
    rw [Nat.add_mul,Nat.add_mul];omega
  have v := cancel pr (show d ∣ c*(t+m*b) by
    rw [Nat.mul_comm]
    exact (Nat.dvd_add_iff_right (Nat.dvd_refl d)).mpr (by rw [←l];exact Nat.dvd_mul_left _ _))
  have st : t+m*b=0 ∨ t+m*b=d := by
    obtain ⟨k,f⟩ := v
    rcases k with _|k
    · rw [Nat.mul_zero] at f;omega
    rw [Nat.mul_succ] at f
    by_cases e : k=0
    · rw [e,Nat.mul_zero] at f;omega
    have := Nat.le_mul_of_pos_right d (show 0<k by omega)
    omega
  rcases st with zero|st
  · have := early h (z:=z) (by change t<d/2;omega)
    have := Nat.le_mul_of_pos_right m near.right
    have h0 : m=0 := by omega
    rw [h0,Nat.zero_mul] at he;omega
  have p : 0<m := by
    apply Nat.lt_of_not_le
    intro z
    rw [show m=0 by omega,Nat.zero_mul,Nat.add_zero] at st
    rw [st,Nat.mul_comm d c] at line
    rw [show m=0 by omega,Nat.zero_mul] at he
    have := Nat.mul_le_mul_right d x;omega
  have y := late h (z:=z) (by change d/2<t;omega)
    (by have := Nat.mul_pos p pd;omega)
  change c-z≤X at y
  have last : X+m*a=1+c := by
    apply Nat.eq_of_mul_eq_mul_right dc
    rw [l,st,Nat.add_mul,Nat.one_mul,Nat.mul_comm c d]
  have := Nat.le_mul_of_pos_left a p
  have := near.left
  omega

end ILR.Joint.Tail
