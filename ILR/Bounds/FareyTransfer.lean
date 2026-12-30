import ILR.Bounds.FareyCross
/-! The criterion is now proved for actual crossings, through any
physical terminal slot, not just arithmetic membership of a cone. -/
namespace ILR.Joint.Previsit.Reset
open Free Spectrum
open Bridge (front front_zero front_bound aligned_prefix residual front_step color_step red blue)
open Direct (addR addL scaleR scaleL bound afford after_setup)
variable {a b c d i j k l n m x y r s t p q z h f g B Y K X : Nat} {H : Int}
noncomputable section


structure Window (a b c d x y Y p m : Nat) : Prop where
  left : 0<det a b x y
  right : 0<det x y c d
  freq : 0<det a b c d
  letter : 0<d
  room : 2≤a+b
  period : (↑(p*m):Int)∣det a b c d
  profile : ∀ Z, Covered p m (c+d) (projection c d Y) Z ↔ Slit p m Z

theorem Window.U (g : Window a b c d x y Y p m) : 0<a+b := (strict_length g.left).1
theorem Window.V (g : Window a b c d x y Y p m) : 0<c+d := (strict_length g.right).2

theorem Tag.window (g : Tag a b c d Y p m) (left : 0<det a b x y) (right : 0<det x y c d) :
    Window a b c d x y Y p (holeWidth c d p m) := by
  have hp := g.large
  have bp := g.blue
  have ra := g.red
  refine ⟨left,right,?_,g.basic.1,by omega,g.basic.2.2.2,?_⟩
  · have f := g.eq
    have := Nat.mul_pos g.cofactor (show 0<p by omega)
    rw [det,←Int.ofNat_mul,←Int.ofNat_mul];omega
  intro Z
  have e (j : Nat) (l : j<c+d) : projection c d Y j=footprint c d (8*(c+d)/Y) j := by
    rw [projection,tailB,rev_mod _ l];rfl
  rw [←g.profile]
  constructor
  · intro h i l
    obtain ⟨j,r,v⟩ := h _ l
    exact ⟨j,r,by rwa [e i l,e j r] at v⟩
  intro h i l
  obtain ⟨j,r,v⟩ := h _ l
  exact ⟨j,r,by rwa [e i l,e j r]⟩

/-- H is the integral translation of this aperture. -/
def Guard (a b c d Y p m : Nat) (H : Int) (i j : Nat) :=
  ∀ r<c+d, ¬Slit p m (cross a b c d Y i j-projection c d Y r-H)

theorem Window.shift (g : Window a b c d x y Y p m) (i j r : Nat) :
    Slit p m (cross a b c d Y i j-projection c d Y r-H) ↔
    Slit p m (cross a b c d Y (i%(a+b)) (j%(c+d))-projection c d Y r-H) := by
  let s := cross a b c d Y (i%(a+b)) (j%(c+d))
  let w := projection c d Y r
  let u := det a b c d*(↑(i/(a+b)):Int)
  have e : (↑(p*m):Int)∣u := Int.dvd_trans g.period (Int.dvd_mul_right _ _)
  rw [residual_cross g.U g.letter]
  change Slit p m (s+u-w-H) ↔ Slit p m (s-w-H)
  exact ⟨fun v => slit_shift v (by rw [show s-w-H-(s+u-w-H)= -u by omega];exact Int.dvd_neg.mpr e),
    fun v => slit_shift v (by rwa [show s+u-w-H-(s-w-H)=u by omega])⟩

theorem Window.translation (g : Window a b c d x y Y p m)
    (bad : ¬Slit p m (det x y c d*t-H)) :
    ∃ r<c+d, ∀ s<c+d,
      ¬Slit p m (projection c d Y r + det (x*t) (y*t) c d - projection c d Y s-H) := by
  apply Classical.byContradiction
  intro h
  apply bad
  apply (g.profile _).mp
  intro i l
  apply Classical.byContradiction
  intro f
  apply h
  refine ⟨i,l,?_⟩
  intro s u w
  apply f
  refine ⟨s,u,?_⟩
  rw [scaleL] at w
  rwa [show projection c d Y i+(det x y c d*t-H)-projection c d Y s =
    projection c d Y i + det x y c d*t-projection c d Y s-H by omega]

theorem Window.realize (g : Window a b c d x y Y p m)
    (bad : ¬Slit p m (det x y c d*t-H)) (total : a+b+c+d≤n) (cost : n*n*n≤t) :
    ∃ i j r, r<c+d ∧ Guard a b c d Y p m H (i%(a+b)) (j%(c+d)) ∧
      Safe a b c d Y (i%(a+b)) (j%(c+d)) ∧
      x*t=front a b i+rev c d Y j+(c-rev c d Y r) ∧
      y*t=i-front a b i+1+tailB c d Y j+(d-tailB c d Y r) := by
  obtain ⟨r,h,s⟩ := g.translation bad
  obtain ⟨e1,e2⟩ := small_suffix (Y:=Y) h
  have npos := g.U
  have thick := budget_gap g.U g.V total cost
  obtain ⟨l,q,z1,z2,_,_⟩ := after_setup (r:=c-rev c d Y r) (s:=1+(d-tailB c d Y r))
    g.left g.right (by omega) (by omega) (by omega) (by omega : n*n≤t)
  have lo : (↑(a*((a+b)*(c+d))):Int)<det a b l q := by
    have u := afford g.left t
    rw [←scaleR,z1,z2,addR] at u
    have v := Direct.bound (show a+b≤n by omega) (show c-rev c d Y r+(1+(d-tailB c d Y r))≤n by omega)
    omega
  have hi : 2*(↑(c+d):Int)≤det l q c d := by
    have u := afford g.right t
    rw [←scaleL,z1,z2,addL] at u
    have v := Direct.bound (show c-rev c d Y r+(1+(d-tailB c d Y r))≤n by omega) (show c+d≤n by omega)
    have a0 : 0<a := by
      by_cases z : a=0
      · have f := g.freq
        rw [z,det,←Int.ofNat_mul,←Int.ofNat_mul,Nat.zero_mul] at f;omega
      omega
    have q1 := Nat.mul_le_mul_right (c+d) g.room
    have q2 := Nat.le_mul_of_pos_left ((a+b)*(c+d)) a0
    omega
  obtain ⟨i,j,lx,ly,_,safe⟩ := intersection (Y:=Y) g.U g.letter g.freq lo hi
  have eq :
      cross a b c d Y i j = projection c d Y r + det (x*t) (y*t) c d := by
    have w : det c d c d=0 := by simp [det,Int.mul_comm]
    rw [←Int.add_zero (cross _ _ _ _ _ _ _),←w]
    unfold cross projection
    rw [←addL,←addL]
    congr 1 <;> omega
  refine ⟨i,j,r,h,?_,safe,by omega,by omega⟩
  intro k hk z
  apply s k hk
  rw [←eq]
  exact (g.shift i j k).mpr z

def Crossed (a b c d Y i h r l m : Nat) : Prop :=
  r<c+d ∧ l+rev c d Y r=front a b i+rev c d Y (h+r) ∧
  m+tailB c d Y r=i-front a b i+1+tailB c d Y (h+r)

theorem Window.exclude (g : Window a b c d x y Y p m)
    (path : Crossed a b c d Y i h r l k)
    (guard : Guard a b c d Y p m H (i%(a+b)) ((h+r)%(c+d)))
    (safe : Safe a b c d Y (i%(a+b)) ((h+r)%(c+d))) :
    l+k=i+h+1 ∧ l<front a b (i+h+1) ∧ ¬Slit p m (det l k c d-H) := by
  obtain ⟨small,x1,y1⟩ := path
  have f := safe.prefix g.U (h:=h) (r:=r) rfl
  have u := front_bound g.U i
  have v := rev_bound (Y:=Y) (c:=c) g.letter (h+r)
  have z := rev_bound (Y:=Y) (c:=c) g.letter r
  refine ⟨by unfold tailB at y1;omega,by omega,?_⟩
  intro t
  apply guard r small
  apply (g.shift i (h+r) r).mp
  unfold cross projection
  rw [←x1,←y1,addL,Int.add_sub_cancel]
  exact t

theorem Window.complete (g : Window a b c d x y Y p m)
    (bad : ¬Slit p m (det x y c d*t-H)) (total : a+b+c+d≤n) (cost : n*n*n≤t) :
    ∃ i h r, Crossed a b c d Y i h r (x*t) (y*t) ∧
      Guard a b c d Y p m H (i%(a+b)) ((h+r)%(c+d)) ∧
      Safe a b c d Y (i%(a+b)) ((h+r)%(c+d)) := by
  obtain ⟨i,j,r,small,guard,safe,x1,y1⟩ := g.realize bad total cost
  have f : j+(c+d-r)+r=j+(c+d)*1 := by omega
  have v := rev_shift (Y:=Y) (c:=c) g.letter j 1
  have z := rev_bound (Y:=Y) (c:=c) g.letter j
  obtain ⟨e1,e2⟩ := small_suffix (Y:=Y) small
  refine ⟨i,j+(c+d-r),r,?_⟩
  rw [f,Nat.mul_one,Nat.add_mod_right]
  refine ⟨⟨small,?_,?_⟩,guard,safe⟩
  · rw [f,v];omega
  rw [f]
  unfold tailB at *
  omega

end
end ILR.Joint.Previsit.Reset
