import ILR.Bounds.TailHole
namespace ILR.Joint.Tail
open Free Spectrum
open Bridge (Slot red blue shade_len mstep lcmList list_spec list_pos slots slots_len
  front front_zero front_bound aligned_prefix residual color_step ramp front_step)
open Direct (addR addL scaleR scaleL bound afford after_setup)
open Kink (order pay positive cancel order_spec)
variable {a b c d i j k l n m x y r s t p q z g Z Y h D : Nat} {A B : Row} {K : Int}

variable {F : Nat}

def tip (Y d c : Nat) : Nat :=
  if d≤3*c then 4*(d+c)/Y else 0

theorem mode (Y d c : Nat) : tip Y d c=0 ∨ d≤3*c := by
  unfold tip;split <;> omega

theorem tip_cost (Y d c : Nat) : tip Y d c*Y≤4*(d+c) := by
  unfold tip;split
  · exact Nat.div_mul_le_self _ _
  rw [Nat.zero_mul];omega

/-- A single reusable bill, fixed before the clock and its competitors run. -/
def Covers (Y F d c : Nat) := ∀ j, 0<j →
  (j≤Y ∨ (d+c-4*tip Y d c≤j ∧ j≤d+c)) → j∣F

structure Tag (Y F a b c d x y p : Nat) : Prop where
  left : 0<det a b x y
  right : 0<det x y c d
  red_pos : 0<c
  blue_pos : 0<d
  size : 0<p
  full : det a b c d=(p:Int)
  prim : c.gcd d=1
  twice : 2≤a+b
  enough : 4*tip Y d c<d+c
  cover : Covers Y F d c
  split : 4*(d+c)<p ∨ (Near a b c d (tip Y d c) p ∧ p≤4*(d+c) ∧ d≤3*c ∧ 0<Y)

theorem Tag.period (g : Tag Y F a b c d x y p) : (p:Int)∣det a b c d := g.full ▸ Int.dvd_refl _
theorem Tag.U (g : Tag Y F a b c d x y p) : 0<a+b := (strict_length g.left).1
theorem Tag.V (g : Tag Y F a b c d x y p) : 0<d+c := by
  have := (strict_length g.right).2;omega

theorem Tag.stable (g : Tag Y F a b c d x y p)
    (ok : Frozen p (d+c) Z (H d c (tip Y d c))) : p∣Z*F := by
  have pd := g.size
  rcases g.split with big|⟨near,less,shape,y0⟩
  · have zero := g.enough
    obtain ⟨t,lo,hi,dv⟩ := ok.price pd (Nat.sub_le (d+c) (4*tip Y d c))
      (unique g.V g.prim (mode _ _ _) big)
    exact Nat.dvd_trans dv (Nat.mul_dvd_mul_left _ (g.cover _ (by omega) (.inr ⟨lo,hi⟩)))
  apply (order_spec pd Z _).mp
  apply g.cover _ (positive pd _)
  left
  by_cases h : order p Z≤Y
  · exact h
  let r := p.gcd Z
  have rp : 0<r := Nat.gcd_pos_of_pos_left _ pd
  have step : r≤tip Y d c := by
    rw [tip,if_pos shape]
    apply (Nat.le_div_iff_mul_le y0).mpr
    rw [Nat.mul_comm]
    exact Nat.le_trans (Nat.mul_le_mul_right r (Nat.le_of_lt (Nat.lt_of_not_ge h))) (by rw [pay];exact less)
  have t : ∀ j≤tip Y d c, ∃ s<d+c, H d c (tip Y d c) s= -((j:Int)*d) := by
    intro j l
    have k := near.reach
    by_cases z : j=0
    · exact ⟨0,g.V,by simp [H,zero,det,z]⟩
    exact ⟨d+c-j, by omega,last l k⟩
  obtain ⟨s,hs,e⟩ := t (r-1) (by omega)
  obtain ⟨u,hu,q⟩ := ok.step pd s hs d
  change (p:Int) ∣ H d c (tip Y d c) s + (r:Int)*d - H d c (tip Y d c) u at q
  rw [e,Int.ofNat_sub rp,Int.natCast_one,Int.sub_mul,Int.one_mul] at q
  exact False.elim (near.clear _ hu
    (by simpa only [show -((r:Int)*d-d)+r*d=(d:Int) by omega] using q))

end ILR.Joint.Tail
