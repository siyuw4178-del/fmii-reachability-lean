import ILR.Bounds.KinkPrefix

namespace ILR.Joint.Kink
open Free Spectrum
open Bridge (Slot red blue shade_len mstep lcmList list_spec list_pos slots slots_len
  front front_zero front_bound aligned_prefix residual color_step ramp front_step)
open Direct (addR addL scaleR scaleL bound afford after_setup)
variable {a b c d i j k l n m x y r s t p q z g Z Y h : Nat} {A B : Row} {K : Int}

def proj (a b c d j : Nat) := det a b (j-bent d c j) (bent d c j)

/-- The directly bridged prefix projected to the left line.
    It includes a red step; the right-hand suffix is measured backwards. -/
def H (a b c d i j : Nat) :=
  det a b (front a b i+1+(j-bent d c j)) (i-front a b i+bent d c j)

def guard (a b c d p i j : Nat) :=
  ∀ r<d+c, ¬ (p:Int) ∣ H a b c d i j-proj a b c d r

theorem residual_H (u : 0<a+b) (d0 : 0<d) (c0 : 0<c) (i j : Nat) :
    H a b c d i j =
    H a b c d (i%(a+b)) (j%(d+c)) + det a b c d*(↑(j/(d+c)):Int) := by
  obtain ⟨hr,hb⟩ := residual u i
  obtain ⟨hl,hg⟩ := bent_res d0 c0 j
  have e : det a b a b=0 := by simp [det,Int.mul_comm]
  unfold H
  rw [show front a b i+1+(j-bent d c j) =
    (front a b (i%(a+b))+1+(j%(d+c)-bent d c (j%(d+c))))+
    a*(i/(a+b))+c*(j/(d+c)) by omega,
    show i-front a b i+bent d c j =
    (i%(a+b)-front a b (i%(a+b))+bent d c (j%(d+c)))+
    b*(i/(a+b))+d*(j/(d+c)) by omega,addR,addR,scaleR,scaleR,e,Int.zero_mul,Int.add_zero]


structure Tag (a b c d x y p : Nat) : Prop where
  left : 0<det a b x y
  right : 0<det x y c d
  prim : a.gcd b=1
  red_pos : 0<c
  blue_pos : 0<d
  size : 4*(d+c)<p
  full : det a b c d=(p:Int)

theorem Tag.period (g : Tag a b c d x y p) : (p:Int)∣det a b c d := g.full ▸ Int.dvd_refl _

theorem Tag.U (g : Tag a b c d x y p) : 0<a+b := (strict_length g.left).1
theorem Tag.V (g : Tag a b c d x y p) : 0<d+c := by
  have := (strict_length g.right).2;omega

theorem Tag.kink (g : Tag a b c d x y p) :
    proj a b c d d=(a:Int)*(↑(d-1))-b ∧
    proj a b c d d=(p:Int)+(b:Int)*↑(c-1)-a := by
  have c0 := g.red_pos
  have d0 := g.blue_pos
  have h : d<d+c := by omega
  have b1 : bent d c d=d-1 := by
    simp [bent,front,Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h]
  rw [proj,b1,show d-(d-1)=1 by omega,det,Int.natCast_one,Int.mul_one]
  have e := g.full
  rw [det] at e
  rw [Int.ofNat_sub d0,Int.ofNat_sub c0,Int.natCast_one,Int.mul_sub,Int.mul_sub,Int.mul_one,
    Int.mul_one]
  omega

theorem gap (prim : a.gcd b=1) (eq : K=(a:Int)*i-b) :
    p.gcd a=1 ∨ ¬(↑(p.gcd a):Int) ∣ K := by
  apply Classical.or_iff_not_imp_left.mpr
  intro ne f
  have v := Int.dvd_trans (Int.ofNat_dvd.mpr (Nat.gcd_dvd_right p a))
    (Int.dvd_mul_right (a:Int) (i:Int))
  have h : (p.gcd a) ∣ b := by
    apply Int.ofNat_dvd.mp
    rw [show (b:Int)=(a:Int)*i-K by omega]
    exact Int.dvd_sub v f
  apply ne
  apply Nat.eq_one_of_dvd_one
  rw [←prim]
  exact Nat.dvd_gcd (Nat.gcd_dvd_right p a) h

theorem Tag.gaps (g : Tag a b c d x y p) :
    (p.gcd a=1 ∨ ¬(↑(p.gcd a):Int) ∣ proj a b c d d) ∧
    (p.gcd b=1 ∨ ¬(↑(p.gcd b):Int) ∣ proj a b c d d) := by
  refine ⟨gap g.prim g.kink.1,?_⟩
  have f := gap (a:=b) (b:=a) (K:=proj a b c d d-p) (p:=p) (i:=c-1)
    (by rw [Nat.gcd_comm,g.prim]) (by have := g.kink.2;omega)
  exact f.imp_right fun h d => h (Int.dvd_sub d (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left _ _)))

theorem small_suffix (h : r<d+c) :
    r-bent d c r≤c ∧ bent d c r≤d := by
  simp only [bent,front,Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h,Nat.mul_zero,Nat.zero_add]
  split <;> omega

theorem Tag.segments (g : Tag a b c d x y p) (h : r<d+c)
    (dv : (p:Int)∣proj a b c d d+(Z:Int)*i-proj a b c d r)
    (hi : 0<i) (hi' : i<order p Z) :
    Hit p Z (proj a b c d d) a d i ∨ Hit p Z (proj a b c d d) b c i := by
  have := g.size
  rcases Nat.lt_trichotomy r d with l|l|l
  · left
    refine ⟨r,l,?_⟩
    have m : bent d c r=r := by
      simp [bent,front,Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h,Nat.min_eq_right (Nat.le_of_lt l),
        Nat.ne_of_lt l]
    have q : proj a b c d r=(a:Int)*r := by rw [proj,m,Nat.sub_self,det,Int.natCast_zero,Int.mul_zero,Int.sub_zero]
    rwa [q] at dv
  · subst r
    exfalso
    apply apart (Z:=Z) (D:=p) (by omega) hi hi'
    rw [Int.natCast_zero,Int.mul_zero,Int.sub_zero]
    rw [show proj a b c d d+(Z:Int)*i-proj a b c d d=(Z:Int)*i by omega] at dv
    exact dv
  right
  refine ⟨d+c-r,by omega,?_⟩
  have m : bent d c r=d := by
    simp [bent,front,Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h,Nat.min_eq_left (Nat.le_of_lt l),
      Nat.ne_of_gt l]
  have t : proj a b c d r=(p:Int)+(b:Int)*↑(d+c-r) := by
    have e := g.full
    rw [det] at e
    rw [proj,m,det,Int.ofNat_sub (Nat.le_of_lt l),Int.ofNat_sub (Nat.le_of_lt h),
      Int.natCast_add,Int.mul_sub,Int.mul_sub,Int.mul_add]
    omega
  rw [t] at dv
  rw [show proj a b c d d+(Z:Int)*i-b*↑(d+c-r)=
    proj a b c d d+(Z:Int)*i-((p:Int)+b*↑(d+c-r))+p by omega]
  exact Int.dvd_add dv (Int.dvd_refl _)

end ILR.Joint.Kink
