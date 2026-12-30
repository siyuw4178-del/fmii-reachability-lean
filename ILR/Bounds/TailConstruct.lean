import ILR.Bounds.TailPrefix
namespace ILR.Joint.Tail
open Free Spectrum
open Bridge (Slot red blue shade_len mstep lcmList list_spec list_pos slots slots_len
  front front_zero front_bound aligned_prefix residual color_step ramp front_step)
open Direct (addR addL scaleR scaleL bound afford after_setup)
open Kink (order pay positive cancel order_spec)
variable {a b c d i j k l n m x y r s t p q z g Z Y h D : Nat} {A B : Row} {K : Int}

variable {F : Nat}

theorem intersection (u : 0<a+b) (v : 0<d+c) (Y : Nat)
    (lo : 0 ≤ det a b x y) (hi : 2*(↑(d+c):Int) ≤ det x y c d) :
    ∃ i j, x = front a b i + (j-bent Y d c j) ∧ y = (i-front a b i) + bent Y d c j := by
  have p := Int.le_trans (proj_le v Y (x+y)) hi
  rw [det,det,←Int.ofNat_mul,←Int.ofNat_mul,←Int.ofNat_mul,←Int.ofNat_mul] at p
  have lb : y≤bent Y d c (x+y) := by
    have e : rev Y d c (x+y) + bent Y d c (x+y) = x+y := by
      unfold bent;have := rev_bound v Y (x+y);omega
    have w := congrArg (fun t => t*d) e
    dsimp only at w
    rw [Nat.add_mul,Nat.add_mul] at w
    apply Nat.le_of_mul_le_mul_right _ v
    rw [Nat.mul_add,Nat.mul_add]
    omega
  have ub : x≤front a b (x+y) := by
    apply Nat.le_of_mul_le_mul_left _ u
    apply Nat.le_trans _ (aligned_prefix a b _)
    unfold det at lo
    rw [←Int.ofNat_mul,←Int.ofNat_mul] at lo
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_comm] at lo ⊢;omega
  let f := fun i => front a b i + rev Y d c (x+y-i)
  have f0 : f 0 ≤ x := by
    simp only [f,front_zero,Nat.sub_zero];unfold bent at lb;have := rev_bound v Y (x+y);omega
  have f1 : x≤f (x+y) := by simp [f,ub,rev_zero]
  have step : ∀ i, i<x+y → f (i+1) ≤ f i + 1 := by
    intro i h
    have := front_step u i
    have g := rev_step v Y (x+y-(i+1))
    rw [show x+y-(i+1)+1=x+y-i by omega] at g
    unfold f;omega
  obtain ⟨i,le,e⟩ := ramp f f0 f1 step
  have := front_bound u i
  have := rev_bound v Y (x+y-i)
  unfold f at e
  exact ⟨i,x+y-i,by rw [straight v];omega,by unfold bent;omega⟩

def proj (Y c d j : Nat) := det (j-bent Y d c j) (bent Y d c j) c d

def cross (Y a b c d i j : Nat) :=
  det (front a b i+1+(j-bent Y d c j)) (i-front a b i+bent Y d c j) c d

def guard (Y a b c d p i j : Nat) :=
  ∀ r<d+c, ¬ (p:Int) ∣ cross Y a b c d i j-proj Y c d r

theorem proj_eq (h : j<d+c) (Y : Nat) : proj Y c d j=H d c (tip Y d c) j := by
  have v : 0<d+c := by omega
  rw [proj,straight v,bent,rev_first h];rfl

theorem residual_cross (u : 0<a+b) (v : 0<d+c) (Y i j : Nat) :
    cross Y a b c d i j =
    cross Y a b c d (i%(a+b)) (j%(d+c)) + det a b c d*(↑(i/(a+b)):Int) := by
  obtain ⟨hr,hb⟩ := residual u i
  obtain ⟨hl,hg⟩ := rev_res v Y j
  have e : det c d c d=0 := by simp [det,Int.mul_comm]
  unfold cross
  rw [straight v,straight v,show front a b i+1+rev Y d c j =
    (front a b (i%(a+b))+1+rev Y d c (j%(d+c)))+a*(i/(a+b))+c*(j/(d+c)) by omega,
    show i-front a b i+bent Y d c j =
    (i%(a+b)-front a b (i%(a+b))+bent Y d c (j%(d+c)))+b*(i/(a+b))+d*(j/(d+c)) by omega,
    addL,addL,scaleL,scaleL,e,Int.zero_mul,Int.add_zero]

theorem Tag.translation (g : Tag Y F a b c d x y p)
    (bad : ¬p∣((det x y c d).toNat*t)*F) :
    ∃ r<d+c, ∀ s<d+c, ¬(p:Int) ∣ proj Y c d r + det (x*t) (y*t) c d - proj Y c d s := by
  have u := g.right
  let h := (det x y c d).toNat
  have h0 : (h:Int)=det x y c d := by dsimp [h];omega
  rw [scaleL,←h0,←Int.ofNat_mul]
  apply Classical.byContradiction
  intro all
  apply bad
  apply g.stable
  intro i hi
  exact Classical.byContradiction (fun b => all ⟨i,hi,fun j l e =>
      b ⟨j,l,by rw [←proj_eq hi,←proj_eq l];exact e⟩⟩)

private theorem add_sub_swap (i j k : Int) : i+j-k=i-k+j := by omega

theorem Tag.shift (g : Tag Y F a b c d x y p) (i j r : Nat) :
    (p:Int) ∣ cross Y a b c d i j-proj Y c d r ↔
    (p:Int) ∣ cross Y a b c d (i%(a+b)) (j%(d+c))-proj Y c d r := by
  have e := Int.dvd_trans g.period (Int.dvd_mul_right _ (↑(i/(a+b)):Int))
  rw [residual_cross g.U g.V,add_sub_swap]
  constructor
  · intro h
    have z := Int.dvd_sub h e
    rwa [Int.add_sub_cancel] at z
  exact fun h => Int.dvd_add h e

theorem margin (tall : 0<det x y c d) (wide : d+c+2≤n) (cost : n*n≤t)
    (e : x*t=i+r) (f : y*t=j+s) (cap : r≤c+1) : 2*(↑(d+c):Int)≤det i j c d := by
  have p : (t:Int)≤det (x*t) (y*t) c d := by
    rw [scaleL]
    have l := Int.mul_le_mul_of_nonneg_right (show 1≤det x y c d by omega) (Int.ofNat_nonneg t)
    simpa using l
  rw [e,f,addL] at p
  change (t:Int)≤det i j c d+((r:Int)*d-s*c) at p
  rw [←Int.ofNat_mul,←Int.ofNat_mul] at p
  have u := Nat.le_trans (Nat.mul_le_mul wide wide) cost
  have d0 := Kink.Thin.y_pos tall
  have v := Nat.mul_le_mul (Nat.le_trans cap (by omega : c+1≤d+c)) (by omega : d≤d+c)
  rw [Nat.add_mul,Nat.mul_add,Nat.mul_comm (d+c) 2] at u
  omega

theorem Tag.realize (g : Tag Y F a b c d x y p) (bad : ¬p∣((det x y c d).toNat*t)*F)
    (total : a+b+c+d≤n) (cost : n*n≤t) :
    ∃ i j r, r<d+c ∧ guard Y a b c d p (i%(a+b)) (j%(d+c)) ∧
      x*t=front a b i+1+(j-bent Y d c j)+(c-(r-bent Y d c r)) ∧
      y*t=i-front a b i+bent Y d c j+(d-bent Y d c r) := by
  obtain ⟨r,h,s⟩ := g.translation bad
  obtain ⟨e1,e2⟩ := small_suffix h Y
  have u := g.twice
  obtain ⟨l,m,z1,z2,lo,hi⟩ := after_setup (r:=1+(c-(r-bent Y d c r))) (s:=d-bent Y d c r)
    g.left g.right (by omega) (by omega) (by omega) cost
  have hi' := margin g.right (by omega : d+c+2≤n) cost z1 z2 (by omega)
  obtain ⟨i,j,lx,ly⟩ := intersection g.U g.V Y lo hi'
  have eq :
      cross Y a b c d i j = proj Y c d r + det (x*t) (y*t) c d := by
    have w : det c d c d=0 := by simp [det,Int.mul_comm]
    rw [←Int.add_zero (cross _ _ _ _ _ _ _),←w]
    unfold cross proj
    rw [←addL,←addL]
    congr 1 <;> omega
  refine ⟨i,j,r,h,?_,by omega,by omega⟩
  intro k hk z
  apply s k hk
  rw [←eq]
  exact (g.shift i j k).mpr z

end ILR.Joint.Tail
