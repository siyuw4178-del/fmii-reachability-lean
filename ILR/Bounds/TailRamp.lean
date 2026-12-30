import ILR.Bounds.TailFrozen
namespace ILR.Joint.Tail
open Free Spectrum
open Bridge (Slot red blue shade_len mstep lcmList list_spec list_pos slots slots_len
  front front_zero front_bound aligned_prefix residual color_step ramp front_step)
open Direct (addR addL scaleR scaleL bound afford after_setup)
open Kink (order pay positive cancel order_spec)
variable {a b c d i j k l n m x y r s t p q z g Z Y h D U V : Nat} {A B : Row} {K : Int}

/-- Red count along the reverse right ring within its first lap. A clipped
    ramp shifts from below to above the line around blue step d/2. -/
def rampR (d c z j : Nat) : Nat :=
  let f := j*c/(d+c)
  max (j-d) (min (c-z) (max f (min (j-d/2) (f+2))))

theorem zero (d c z : Nat) : rampR d c z 0=0 := by simp [rampR]
theorem end_lap (d c z : Nat) : rampR d c z (d+c)=c := by dsimp only [rampR];omega

theorem atom (h : j≤d+c) : rampR d c z j ≤ c ∧ rampR d c z j≤j ∧
    j-rampR d c z j≤d := by
  have e : j*c/(d+c)≤j := Nat.div_le_of_le_mul
    (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_add_left c d)) (Nat.le_of_eq (Nat.mul_comm ..)))
  dsimp only [rampR];omega

private theorem upmax (u : a≤b) (v : c≤d) : max a c ≤ max b d := by omega
private theorem upmin (u : a≤b) (v : c≤d) : min a c ≤ min b d := by omega

theorem move (v : 0<d+c) (z j : Nat) :
    rampR d c z j≤rampR d c z (j+1) ∧ rampR d c z (j+1)≤rampR d c z j+1 := by
  have l := (Nat.le_div_iff_mul_le v).mpr (Nat.le_trans (Nat.div_mul_le_self (j*c) (d+c))
    (Nat.mul_le_mul_right c (Nat.le_succ j)))
  have h : (j+1)*c/(d+c)<j*c/(d+c)+1+1 := by
    have f := (Nat.div_lt_iff_lt_mul v).mp (Nat.lt_succ_self (j*c/(d+c)))
    apply (Nat.div_lt_iff_lt_mul v).mpr
    rw [Nat.succ_mul,Nat.succ_mul]
    change j*c<(j*c/(d+c)+1)*(d+c) at f
    omega
  change j*c/(d+c)≤(j+1)*c/(d+c) at l
  dsimp only [rampR]
  constructor
  · apply upmax (by omega)
    apply upmin (by omega)
    apply upmax l
    apply upmin (by omega) (by omega)
  simp only [←Nat.add_max_add_right,←Nat.add_min_add_right]
  apply upmax (by omega)
  apply upmin (by omega)
  apply upmax (by omega)
  apply upmin (by omega) (by omega)

theorem lead (h : j≤d+c) :
    (d+c)*rampR d c z j≤j*c+2*(d+c) := by
  have v := Nat.mul_div_le (j*c) (d+c)
  have e : rampR d c z j≤j-d ∨ rampR d c z j≤j*c/(d+c)+2 := by
    dsimp only [rampR];omega
  rcases e with e|e
  · have g := Nat.mul_le_mul_left (d+c) e
    have k : (d+c)*(j-d)≤j*c := by
      by_cases le : d≤j
      · have t := Nat.mul_le_mul_right d h
        rw [Nat.mul_sub,Nat.add_mul d c j,Nat.mul_comm d j,Nat.mul_comm c j]
        omega
      rw [show j-d=0 by omega,Nat.mul_zero];omega
    omega
  have g := Nat.mul_le_mul_left (d+c) e
  rw [Nat.mul_add,Nat.mul_comm (d+c) 2] at g
  omega

def H (d c z j : Nat) := det (rampR d c z j) (j-rampR d c z j) c d

theorem hint (h : j≤d+c) : H d c z j=
    (↑((d+c)*rampR d c z j):Int)-↑(j*c) := by
  have := (atom (z:=z) h).2.1
  rw [H,det,Int.ofNat_sub this,Int.sub_mul,Int.ofNat_mul,Int.natCast_add,
    Int.ofNat_mul j c,Int.add_mul,Int.mul_comm (rampR d c z j:Int) d,
    Int.mul_comm (rampR d c z j:Int) c]
  omega

theorem base (h : j≤d+c) : -(↑((z+1)*(d+c)):Int) ≤ H d c z j ∧
    H d c z j≤2*(↑(d+c):Int) := by
  have e := lead (z:=z) h
  have f := Nat.mul_le_mul_right c h
  have w := Nat.mul_le_mul_left (d+c) (show c≤(c-z)+z by omega)
  have u := Nat.mul_le_mul_left (d+c)
    (show min (c-z) (j*c/(d+c)) ≤ rampR d c z j by dsimp only [rampR];omega)
  have k := Nat.mod_add_div (j*c) (d+c)
  rw [hint h,Nat.succ_mul,Nat.mul_comm z]
  rw [Nat.mul_add] at w
  by_cases v : 0<d+c
  · have := Nat.mod_lt (j*c) v
    rcases Nat.le_total (c-z) (j*c/(d+c)) with l|l
    · rw [Nat.min_eq_left l] at u;omega
    rw [Nat.min_eq_right l] at u;omega
  simp only [show d=0 by omega,show c=0 by omega,Nat.zero_add,Nat.zero_mul,
    Nat.mul_zero,Int.ofNat_zero];omega

theorem bulk (v : 0<d+c) (use : z=0 ∨ d≤3*c) (h : j+4*z≤d+c) :
    -(↑(d+c):Int)<H d c z j := by
  have f : j*c≤(d+c)*(c-z) := by
    rcases use with u|u
    · rw [u,Nat.sub_zero];exact Nat.mul_le_mul_right c (by omega)
    have t := Nat.mul_le_mul_right c h
    have s := Nat.mul_le_mul_right z (by omega : d+c≤4*c)
    rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_comm z c] at t
    rw [Nat.mul_assoc] at s
    rw [Nat.mul_sub];omega
  have u : rampR d c z j≥j*c/(d+c) := by
    have := Nat.div_le_of_le_mul f
    dsimp only [rampR];omega
  have w := Nat.mul_le_mul_left (d+c) u
  have := Nat.mod_add_div (j*c) (d+c)
  have := Nat.mod_lt (j*c) v
  rw [hint (by omega)];omega

theorem last (h : j≤z) (k : z≤c) :
    H d c z (d+c-j)= -((j:Int)*d) := by
  have u : rampR d c z (d+c-j)=c-j := by dsimp only [rampR];omega
  rw [H,u,show d+c-j-(c-j)=d by omega,det,Int.ofNat_sub (by omega : j≤c),
    Int.sub_mul,Int.mul_comm (d:Int) c]
  omega

theorem unique (v : 0<d+c) (pr : c.gcd d=1) (use : z=0 ∨ d≤3*c)
    (large : 4*(d+c)<D) (i j : Nat) (lo : i<j) (hi : j<d+c-4*z) :
    ¬(D:Int)∣H d c z i-H d c z j := by
  intro hit
  have il := bulk (j:=i) v use (by omega)
  have jl := bulk (j:=j) v use (by omega)
  have iu := (base (j:=i) (z:=z) (d:=d) (c:=c) (by omega)).2
  have ju := (base (j:=j) (z:=z) (d:=d) (c:=c) (by omega)).2
  have eq : H d c z i=H d c z j := by
    apply Classical.byContradiction
    intro ne
    have := Nat.le_of_dvd (by omega : 0<(H d c z i-H d c z j).natAbs)
      (Int.natAbs_dvd_natAbs.mpr hit)
    simp only [Int.natAbs_ofNat] at this;omega
  rw [hint (by omega),hint (by omega)] at eq
  have bd : d+c∣c*(j-i) := by
    have e := Nat.dvd_sub
      (Nat.dvd_mul_right (d+c) (rampR d c z j))
      (Nat.dvd_mul_right (d+c) (rampR d c z i))
    rw [Nat.mul_comm,Nat.sub_mul]
    rwa [show j*c-i*c=(d+c)*rampR d c z j-(d+c)*rampR d c z i by omega]
  have cc : (d+c).gcd c=1 := by rw [Nat.gcd_comm,Nat.gcd_add_self_right,pr]
  have := Nat.le_of_dvd (by omega : 0<j-i) (cancel cc bd)
  omega

end ILR.Joint.Tail
