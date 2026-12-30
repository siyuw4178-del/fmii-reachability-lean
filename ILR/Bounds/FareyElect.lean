import ILR.Bounds.FareyPlan
/-! Selecting the slowest left and fastest right using only primitivity
on the right.  The two extrema are chosen successively and do not need
a common rational rescaling. -/
namespace ILR.Joint.Previsit.Reset
open Free Spectrum
open Bridge (Slot red blue shade_len mstep lcmList list_spec list_pos slots slots_len
  front front_zero front_bound aligned_prefix residual color_step front_step)
open Direct (addR addL scaleR scaleL)
variable {a b c d i j k l n m x y r s t p q z h Y : Nat} {A B : Row} {L : List Nat}

variable {S P : List Nat} {u v : Nat × Nat} {K : Nat}


theorem project (pr : Prime p) (g : Nat.gcd c d=1)
    (dv : (p:Int)∣det a b c d) (dw : (p:Int)∣det i j c d) :
    (p:Int)∣det a b i j := by
  rw [flip_det,Int.dvd_neg] at dw
  by_cases h : p∣c
  · have z : ¬(p:Int)∣d := by
      rw [Int.ofNat_dvd]
      intro h'
      have w := Nat.dvd_gcd h h'
      rw [g] at w
      have := Nat.eq_one_of_dvd_one w
      have := pr.1
      omega
    apply stripInt pr z
    rw [show (d:Int)*det a b i j=(j:Int)*det a b c d+(b:Int)*det c d i j by
      simp only [det,Int.mul_sub,Int.sub_mul,Int.mul_comm,Int.mul_assoc,Int.mul_left_comm];omega]
    exact Int.dvd_add (Int.dvd_trans dv (Int.dvd_mul_left _ _)) (Int.dvd_trans dw (Int.dvd_mul_left _ _))
  apply stripInt pr (E:=(c:Int)) (fun z => h (Int.ofNat_dvd.mp z))
  rw [show (c:Int)*det a b i j=(i:Int)*det a b c d+(a:Int)*det c d i j by
    simp only [det,Int.mul_sub,Int.sub_mul,Int.mul_comm,Int.mul_assoc,Int.mul_left_comm];omega]
  exact Int.dvd_add (Int.dvd_trans dv (Int.dvd_mul_left _ _)) (Int.dvd_trans dw (Int.dvd_mul_left _ _))

def Touch (p : Nat) (A B : Row) :=
  ∃ u∈A, ∃ v∈B, (p:Int)∣wedge u v

theorem elect (s : Side x y A B) (pr : Prime p) (prim : ∀ v∈B, Nat.gcd v.1 v.2=1)
    (hit : Touch p A B) : ∃ u∈A, ∃ v∈B, (p:Int)∣wedge u v ∧
      (∀ w∈A, 0<wedge u w → ¬(p:Int)∣wedge w v) ∧
      (∀ w∈B, 0<wedge w v → ¬(p:Int)∣wedge w v) := by
  obtain ⟨u,hu,⟨c,d⟩,hv,he⟩ := hit
  obtain ⟨i,j,_,_,⟨f,w,hw,g⟩,_,hi⟩ := extremes
    (S:=fun i j => (i,j)∈B ∧ ∃w∈A, (p:Int)∣det w.1 w.2 i j) (n:=mass B)
    (fun _ _ h => ⟨(strict_length (s.2 _ h.1)).2,mass_ge h.1⟩)
    (x:=c) (y:=d) ⟨hv,u,hu,he⟩
  obtain ⟨_,_,a,b,_,⟨l,e⟩,lo⟩ := extremes
    (S:=fun a b => (a,b)∈A ∧ (p:Int)∣det a b i j) (n:=mass A)
    (fun _ _ h => ⟨(strict_length (s.1 _ h.1)).1,mass_ge h.1⟩)
    (x:=w.1) (y:=w.2) ⟨hw,g⟩
  refine ⟨(a,b),l,(i,j),f,e,?_,?_⟩
  · rintro ⟨k,m⟩ z t bad
    have h := (lo k m ⟨z,bad⟩).2
    rw [flip_det] at h
    change 0<det a b k m at t;omega
  rintro ⟨k,m⟩ z t bad
  have h := (hi k m ⟨z,(a,b),l,project (i:=k) (j:=m) pr (prim _ f) e bad⟩).1
  rw [flip_det] at h
  change 0<det k m i j at t;omega

structure ReadyRows (A B : Row) (x y Y : Nat) : Prop where
  size : 5≤Y
  red : 0<x
  blue : 0<y
  ratio : x≤Y*y
  side : Side x y A B
  ca : Clean A
  cb : Clean B
  left : ∀u∈A, 0<u.2 ∧ u.2<u.1
  right : ∀v∈B, 0<v.1 ∧ 0<v.2 ∧ Nat.gcd v.1 v.2=1 ∧ v.1+v.2≤Y*v.2

def Shade (Y : Nat) (u v : Nat×Nat) :=
   256*((u.1+u.2)*(v.1+v.2))<Y*Y ∧ 4*(8*(v.1+v.2)/Y)≤u.1+u.2

structure Useful (A B : Row) (S : List Nat) (x y Y p : Nat) : Prop where
  prime : Prime p
  big : Y<p
  outside : p∉S
  touch : Touch p A B
  clean : ∀u∈A, ∀v∈B, (p:Int)∣wedge u v → Shade Y u v
  hand : ∀v∈B, ¬(p:Int)∣det x y v.1 v.2
  quick : ∀q∈S,∀v∈B, ¬(p:Int)∣det q 1 v.1 v.2

theorem selectTag (g : ReadyRows A B x y Y) (h : Useful A B S x y Y p) :
    ∃ u∈A, ∃ v∈B, ∃ m, Tag u.1 u.2 v.1 v.2 Y p m ∧
      (∀ w∈A, 0<wedge u w → ¬(p:Int)∣wedge w v) ∧
      (∀ w∈B, 0<wedge w v → ¬(p:Int)∣wedge w v) := by
  obtain ⟨u,f,v,l,d,r,s⟩ := elect g.side h.prime (fun _ e => (g.right _ e).2.2.1) h.touch
  have t := h.clean _ f _ l d
  have a := g.side.1 _ f
  have b := g.side.2 _ l
  have z := cut_increasing (strict_length a).1 (strict_length b).2 a b
  obtain ⟨m,e⟩ := Int.ofNat_dvd.mp (show (p:Int)∣(↑(det u.1 u.2 v.1 v.2).toNat:Int) by
    rw [Int.toNat_of_nonneg (Int.le_of_lt z)];exact d)
  have mp : 0<m := by by_cases h : m=0; simp [h] at e;omega;omega
  rw [Nat.mul_comm] at e
  refine ⟨u,f,v,l,m,⟨g.size,h.big,h.prime,mp,(g.left _ f).1,(g.left _ f).2,
    (g.right _ l).2.2.1,?_,t.1,t.2⟩,r,s⟩
  rw [det,←Int.ofNat_mul,←Int.ofNat_mul] at e z
  omega

end ILR.Joint.Previsit.Reset
