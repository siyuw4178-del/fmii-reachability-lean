import ILR.Bounds.PrevisitCross

namespace ILR.Joint.Previsit
open Free Spectrum
open Bridge (front front_zero front_bound aligned_prefix residual front_step)
open Direct (addR addL scaleR scaleL bound afford after_setup)
variable {a b c d i j k l n m x y r s t p q z h : Nat}

structure Tag (a b c d x y p : Nat) : Prop where
  left : 0<det a b x y
  right : 0<det x y c d
  freq : 0<det a b c d
  pr : Prime p
  size : c+d<p
  period : (p:Int) ∣ det a b c d
  active : ¬(p:Int) ∣ det x y c d

theorem Tag.U (g : Tag a b c d x y p) : 0<a+b := (strict_length g.left).1
theorem Tag.V (g : Tag a b c d x y p) : 0<c+d := (strict_length g.right).2

private theorem add_sub_swap (i j k : Int) : i+j-k=i-k+j := by omega

theorem Tag.shift (g : Tag a b c d x y p) (i j r : Nat) :
    (p:Int) ∣ cross a b c d i j-projection c d r ↔
    (p:Int) ∣ cross a b c d (i%(a+b)) (j%(c+d))-projection c d r := by
  have e := Int.dvd_trans g.period (Int.dvd_mul_right _ (↑(i/(a+b)):Int))
  rw [residual_cross g.U g.V i j,add_sub_swap]
  constructor
  · intro h
    have z := Int.dvd_sub h e
    rwa [Int.add_sub_cancel] at z
  exact fun h => Int.dvd_add h e

theorem Tag.translation (g : Tag a b c d x y p) (bad : ¬p∣t) :
    ∃ r<c+d, ∀ s<c+d,
      ¬(p:Int) ∣ projection c d r + det (x*t) (y*t) c d - projection c d s := by
  have u := g.right
  let h := (det x y c d).toNat
  have h0 : (h:Int)=det x y c d := by dsimp [h];omega
  have e : ¬p∣h := by
    intro dv
    exact g.active (by rw [←h0];exact Int.ofNat_dvd.mpr dv)
  have q := Direct.outside g.pr g.V g.size (show ¬p∣h*t from fun z => bad (strip g.pr e z))
    (projection c d)
  rw [scaleL,←h0,←Int.ofNat_mul]
  exact q

/-- A single blue transfer, stopping at any physical right slot.
    The witness always satisfies both the congruence and self-isolation guards. -/
theorem Tag.realize (g : Tag a b c d x y p) (bad : ¬p∣t)
    (total : a+b+c+d≤n) (cost : n*n*n≤t) :
    ∃ i j r, r<c+d ∧ Guard a b c d p (i%(a+b)) (j%(c+d)) ∧
      Safe a b c d (i%(a+b)) (j%(c+d)) ∧
      x*t=front a b i+rev c d j+(c-rev c d r) ∧
      y*t=i-front a b i+1+tailB c d j+(d-tailB c d r) := by
  obtain ⟨r,h,s⟩ := g.translation bad
  obtain ⟨e1,e2⟩ := small_suffix h
  have npos := g.U
  have thick := budget_gap g.U g.V total cost
  obtain ⟨l,m,z1,z2,_,hi⟩ := after_setup (r:=c-rev c d r) (s:=1+(d-tailB c d r))
    g.left g.right (by omega) (by omega) (by omega) (by omega : n*n≤t)
  have lo : (↑(a*((a+b)*(c+d))):Int)<det a b l m := by
    have u := afford g.left t
    rw [←scaleR,z1,z2,addR] at u
    have v := Direct.bound (show a+b≤n by omega) (show c-rev c d r+(1+(d-tailB c d r))≤n by omega)
    omega
  obtain ⟨i,j,lx,ly,_,safe⟩ := intersection g.U g.V g.freq lo hi
  have eq :
      cross a b c d i j = projection c d r + det (x*t) (y*t) c d := by
    have w : det c d c d=0 := by simp [det,Int.mul_comm]
    rw [←Int.add_zero (cross _ _ _ _ _ _),←w]
    unfold cross projection
    rw [←addL,←addL]
    congr 1 <;> omega
  refine ⟨i,j,r,h,?_,safe,by omega,by omega⟩
  intro k hk z
  apply s k hk
  rw [←eq]
  exact (g.shift i j k).mpr z

/-- A transferred path, starting at left slot i, taking one blue edge
and h further right steps to reverse-index r. Completing those h steps by
another r on the right identifies its exact colour counts. -/
def Crossed (a b c d i h r l m : Nat) : Prop :=
  r<c+d ∧ l+rev c d r=front a b i+rev c d (h+r) ∧
  m+tailB c d r=i-front a b i+1+tailB c d (h+r)

/-- Both exclusion properties at every stopping state, not just the origin. -/
theorem Tag.exclude (g : Tag a b c d x y p)
    (path : Crossed a b c d i h r l m)
    (guard : Guard a b c d p (i%(a+b)) ((h+r)%(c+d)))
    (safe : Safe a b c d (i%(a+b)) ((h+r)%(c+d))) :
    l+m=i+h+1 ∧ l<front a b (i+h+1) ∧ ¬(p:Int)∣det l m c d := by
  obtain ⟨small,x1,y1⟩ := path
  have f := safe.prefix g.U (h:=h) (r:=r) rfl
  have u := front_bound g.U i
  have v := rev_bound g.V (h+r)
  have z := rev_bound g.V r
  refine ⟨by unfold tailB at y1;omega,by omega,?_⟩
  intro t
  apply guard r small
  apply (g.shift i (h+r) r).mp
  unfold cross projection
  rw [←x1,←y1,addL,Int.add_sub_cancel]
  exact t

theorem Tag.complete (g : Tag a b c d x y p) (bad : ¬p∣t)
    (total : a+b+c+d≤n) (cost : n*n*n≤t) :
    ∃ i h r, Crossed a b c d i h r (x*t) (y*t) ∧
      Guard a b c d p (i%(a+b)) ((h+r)%(c+d)) ∧
      Safe a b c d (i%(a+b)) ((h+r)%(c+d)) := by
  obtain ⟨i,j,r,small,guard,safe,x1,y1⟩ := g.realize bad total cost
  have f : j+(c+d-r)+r=j+(c+d)*1 := by omega
  have v := rev_shift g.V j 1
  have z := rev_bound g.V j
  obtain ⟨e1,e2⟩ := small_suffix small
  refine ⟨i,j+(c+d-r),r,?_⟩
  rw [f,Nat.mul_one,Nat.add_mod_right]
  refine ⟨⟨small,?_,?_⟩,guard,safe⟩
  · rw [f,v];omega
  rw [f]
  unfold tailB at *
  omega

end ILR.Joint.Previsit
