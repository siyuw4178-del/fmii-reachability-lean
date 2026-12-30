import ILR.Bounds.FareyShift

/-! Numerical admission criterion. The paper chose a conservative
factor 2048. Here 256 already suffices for this local assertion. -/
namespace ILR.Joint.Previsit.Reset
open Free Spectrum
variable {a b c d i j k l n m x y r s t p q z h f g B Y K U V X : Nat}



theorem from_cut (yp : 0<Y) (lp : Y<p) (mp : 0<m) (bp : 0<b)
    (left : b<a) (prim : c.gcd d=1) (e : a*d=b*c+m*p)
    (slim : 256*((a+b)*(c+d))<Y*Y) (room : 4*B≤a+b)
    (bound : B*Y≤8*(c+d)) (near : m≤B) : Near a b c d m p B := by
  have p0 : 0<p := Nat.lt_trans yp lp
  have d0 : 0<d := by
    by_cases z : d=0
    · rw [z,Nat.mul_zero] at e
      have := Nat.mul_pos mp p0
      omega
    omega
  have h0 : (c+d)*b<(a+b)*d := by
    rw [Nat.add_mul,Nat.add_mul,Nat.mul_comm c b,Nat.mul_comm d b]
    have := Nat.mul_pos mp p0
    omega
  have h1 := Nat.mul_le_mul_left ((c+d)*b) bound
  have h2 := Nat.mul_le_mul_right (8*(c+d)) (Nat.le_of_lt h0)
  have h3 := Nat.mul_lt_mul_of_pos_right slim d0
  have f : 32*((c+d)*b*B)*Y < Y*d*Y := by
    rw [Nat.mul_assoc 32, Nat.mul_assoc ((c+d)*b)]
    apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 32 (Nat.le_trans h1 h2))
    have equal : 32*((a+b)*d*(8*(c+d)))=256*((a+b)*(c+d))*d := by
      rw [show 256=32*8 by decide]
      simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
    rw [equal,Nat.mul_assoc Y,Nat.mul_comm d Y,←Nat.mul_assoc Y]
    exact h3
  have h4 := Nat.lt_of_mul_lt_mul_right f
  have h5 := Nat.mul_le_mul_right d (Nat.le_of_lt lp)
  refine ⟨e,mp,near,p0,by omega,bp,prim,?_,by omega⟩
  have h6 := Nat.mul_le_mul_left B bound
  have h7 := Nat.mul_le_mul_right B (Nat.le_mul_of_pos_right (c+d) bp)
  apply Nat.lt_of_mul_lt_mul_right (a:=Y)
  rw [Nat.mul_assoc 4,Nat.mul_assoc B,Nat.mul_comm d Y]
  rw [Nat.mul_left_comm B 8, Nat.mul_comm B (c+d)] at h6
  omega

def holeWidth (c d p m : Nat) := if m*p≤8*(c+d) then 1 else m

structure Tag (a b c d Y p m : Nat) : Prop where
  cut : 5≤Y
  large : Y<p
  prime : Prime p
  cofactor : 0<m
  blue : 0<b
  red : b<a
  prim : c.gcd d=1
  eq : a*d=b*c+m*p
  slim : 256*((a+b)*(c+d))<Y*Y
  room : 4*(8*(c+d)/Y)≤a+b

theorem Tag.basic (g : Tag a b c d Y p m) :
    0<d ∧ 0<holeWidth c d p m ∧ holeWidth c d p m≤Y ∧
    (↑(p*holeWidth c d p m):Int)∣det a b c d := by
  have slim := g.slim
  have e := g.eq
  have b0 := g.blue
  have yp := g.cut
  have p0 := g.large
  have mp := g.cofactor
  have pos := Nat.mul_pos mp (show 0<p by omega)
  have d0 : 0<d := by
    by_cases z : d=0
    · rw [z,Nat.mul_zero] at e;omega
    omega
  have k : m≤Y := by
    have g := Nat.mul_le_mul (show a≤a+b by omega) (show d≤c+d by omega)
    have q := Nat.mul_le_mul_left m (show Y≤p by omega)
    exact Nat.le_of_mul_le_mul_right (by omega) (show 0<Y by omega)
  have w : det a b c d=(↑(m*p):Int) := by
    rw [det,←Int.ofNat_mul,←Int.ofNat_mul];omega
  rw [w,Int.ofNat_dvd]
  unfold holeWidth
  split
  · exact ⟨d0,by omega,by omega,by rw [Nat.mul_one];exact Nat.dvd_mul_left _ _⟩
  exact ⟨d0,mp,k,by rw [Nat.mul_comm];exact Nat.dvd_refl _⟩

theorem Tag.profile (g : Tag a b c d Y p m) (Z : Int) :
    Covered p (holeWidth c d p m) (c+d) (footprint c d (8*(c+d)/Y)) Z ↔
    Slit p (holeWidth c d p m) Z := by
  have yp := g.cut
  have lp := g.large
  unfold holeWidth
  split
  next h =>
    have z : 0<Y := by omega
    have h1 := Nat.mul_le_mul_left m (show Y≤p by omega)
    have h2 := (Nat.le_div_iff_mul_le z).mpr (Nat.le_trans h1 h)
    exact near_profile g.prime (from_cut z lp g.cofactor g.blue g.red g.prim g.eq g.slim
      g.room (Nat.div_mul_le_self _ _) h2) Z
  next h =>
    rw [Nat.mul_comm m p] at h
    exact far_profile g.basic.1 (by omega) (by omega) _ _

end ILR.Joint.Previsit.Reset
