import ILR.Bounds.OrbitGuard

namespace ILR.Joint.Direct
open Free Bridge Spectrum
variable {a b c d i j k l n m x y r s t p q Y : Nat} {A B : Row} {L : List Nat}

/-- Conditions on one labelled pair; p is not required to equal its determinant. -/
structure Tag (a b c d x y p : Nat) : Prop where
  left : 0<det a b x y
  right : 0<det x y c d
  pr : Prime p
  size : d+c<p
  period : (p:Int) ∣ det a b c d
  active : ¬(p:Int) ∣ det a b x y

theorem Tag.U (g : Tag a b c d x y p) : 0<a+b := (strict_length g.left).1
theorem Tag.V (g : Tag a b c d x y p) : 0<d+c := by
  have := (strict_length g.right).2;omega

private theorem add_sub_swap (i j k : Int) : i+j-k=i-k+j := by omega

theorem Tag.shift (g : Tag a b c d x y p) (i j r : Nat) :
    (p:Int) ∣ H a b c d i j-D a b c d r ↔
    (p:Int) ∣ H a b c d (i%(a+b)) (j%(d+c))-D a b c d r := by
  have e := Int.dvd_trans g.period (Int.dvd_mul_right _ (↑(j/(d+c)):Int))
  rw [residual_H g.U g.V i j,add_sub_swap]
  constructor
  · intro h
    have z := Int.dvd_sub h e
    rwa [Int.add_sub_cancel] at z
  exact fun h => Int.dvd_add h e

theorem Tag.translation (g : Tag a b c d x y p) (bad : ¬p∣t) :
    ∃ r<d+c, ∀ s<d+c,
      ¬(p:Int) ∣ D a b c d r + det a b (x*t) (y*t) - D a b c d s := by
  have u := g.left
  let h := (det a b x y).toNat
  have h0 : (h:Int)=det a b x y := by dsimp [h];omega
  have e : ¬p∣h := by
    intro dv
    exact g.active (by rw [←h0];exact Int.ofNat_dvd.mpr dv)
  have q := outside g.pr g.V g.size (show ¬p∣h*t from fun z => bad (strip g.pr e z))
    (D a b c d)
  rw [scaleR,←h0,←Int.ofNat_mul]
  exact q

theorem small_suffix (h : r<d+c) :
    r-front d c r≤c ∧ front d c r≤d := by
  simp only [front,Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h,Nat.mul_zero,Nat.zero_add]
  omega

/-- Reach a legal entry and a real (possibly intermediate) stopping slot r.
    Once the access walk is completed to the right-hand origin, use the
    c+d−r suffix; for r=0 we deliberately traverse a full cycle. -/
theorem Tag.realize (g : Tag a b c d x y p) (bad : ¬p∣t)
    (total : a+b+c+d≤n) (cost : n*n≤t) :
    ∃ i j r, r<d+c ∧ guard a b c d p (i%(a+b)) (j%(d+c)) ∧
      x*t=front a b i+1+(j-front d c j)+(c-(r-front d c r)) ∧
      y*t=i-front a b i+front d c j+(d-front d c r) := by
  obtain ⟨r,h,s⟩ := g.translation bad
  obtain ⟨e1,e2⟩ := small_suffix h
  have u := g.U
  obtain ⟨l,m,z1,z2,lo,hi⟩ := after_setup (r:=1+(c-(r-front d c r))) (s:=d-front d c r)
    g.left g.right (by omega) (by omega) (by omega) cost
  obtain ⟨i,j,lx,ly⟩ := intersection g.U (by have := g.V;omega) lo hi
  have eq :
      H a b c d i j + det a b c d = D a b c d r + det a b (x*t) (y*t) := by
    unfold H D
    rw [←addR,←addR]
    congr 1 <;> omega
  refine ⟨i,j,r,h,?_,by omega,by omega⟩
  intro k hk z
  apply s k hk
  rw [←eq,add_sub_swap]
  exact Int.dvd_add ((g.shift i j k).mpr z) g.period

end ILR.Joint.Direct
