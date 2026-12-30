import ILR.Bounds.KinkSegments

namespace ILR.Joint.Kink
open Free Spectrum
open Bridge (Slot red blue shade_len mstep lcmList list_spec list_pos slots slots_len
  front front_zero front_bound aligned_prefix residual color_step ramp front_step)
open Direct (addR addL scaleR scaleL bound afford after_setup)
variable {a b c d i j k l n m x y r s t p q z g Z Y h : Nat} {A B : Row} {K : Int}

/-- Stability at every right slot forces a bounded translation order,
    for arbitrary positive determinant, not just prime modulus. -/
theorem Tag.stable (g : Tag a b c d x y p)
    (all : ∀ r<d+c, ∃ s<d+c, (p:Int)∣proj a b c d r + Z - proj a b c d s) :
    order p Z≤8 := by
  have orbit (i : Nat) : ∃ r<d+c,
      (p:Int) ∣ proj a b c d d + (Z:Int)*i - proj a b c d r := by
    induction i with
    | zero => exact ⟨d,by have := g.red_pos;omega,by simp⟩
    | succ i ih =>
      obtain ⟨r,h,f⟩ := ih
      obtain ⟨s,l,e⟩ := all r h
      refine ⟨s,l,?_⟩
      rw [Int.natCast_add,Int.mul_add,Int.natCast_one,Int.mul_one]
      rw [show proj a b c d d+((Z:Int)*i+Z)-proj a b c d s =
        proj a b c d d+(Z:Int)*i-proj a b c d r +
          (proj a b c d r +Z-proj a b c d s) by omega]
      exact Int.dvd_add f e
  apply bound_q (by have := g.size;omega) g.size g.gaps.1 g.gaps.2
  intro i hi hb
  obtain ⟨r,hr,dv⟩ := orbit i
  exact g.segments hr dv hi hb

theorem Tag.translation (g : Tag a b c d x y p)
    (bad : ¬p∣((det a b x y).toNat*t)*840) :
    ∃ r<d+c, ∀ s<d+c,
      ¬(p:Int) ∣ proj a b c d r + det a b (x*t) (y*t) - proj a b c d s := by
  have u := g.left
  let h := (det a b x y).toNat
  have h0 : (h:Int)=det a b x y := by dsimp [h];omega
  rw [scaleR,←h0,←Int.ofNat_mul]
  apply Classical.byContradiction
  intro all
  apply bad
  apply guard_cost (by have := g.size;omega)
  apply g.stable
  intro i hi
  exact Classical.byContradiction (fun b => all ⟨i,hi,fun j l e => b ⟨j,l,e⟩⟩)

private theorem add_sub_swap (i j k : Int) : i+j-k=i-k+j := by omega

theorem Tag.shift (g : Tag a b c d x y p) (i j r : Nat) :
    (p:Int) ∣ H a b c d i j-proj a b c d r ↔
    (p:Int) ∣ H a b c d (i%(a+b)) (j%(d+c))-proj a b c d r := by
  have e := Int.dvd_trans g.period (Int.dvd_mul_right _ (↑(j/(d+c)):Int))
  rw [residual_H g.U g.blue_pos g.red_pos i j,add_sub_swap]
  constructor
  · intro h
    have z := Int.dvd_sub h e
    rwa [Int.add_sub_cancel] at z
  exact fun h => Int.dvd_add h e


/-- Reach a legal entry and a real (possibly intermediate) stopping slot r.
    Once the access walk is completed to the right-hand origin, use the
    c+d−r suffix; for r=0 we deliberately traverse a full cycle. -/
theorem Tag.realize (g : Tag a b c d x y p) (bad : ¬p∣((det a b x y).toNat*t)*840)
    (total : a+b+c+d≤n) (cost : n*n≤t) :
    ∃ i j r, r<d+c ∧ guard a b c d p (i%(a+b)) (j%(d+c)) ∧
      x*t=front a b i+1+(j-bent d c j)+(c-(r-bent d c r)) ∧
      y*t=i-front a b i+bent d c j+(d-bent d c r) := by
  obtain ⟨r,h,s⟩ := g.translation bad
  obtain ⟨e1,e2⟩ := small_suffix h
  have u := g.U
  obtain ⟨l,m,z1,z2,lo,hi⟩ := after_setup (r:=1+(c-(r-bent d c r))) (s:=d-bent d c r)
    g.left g.right (by omega) (by omega) (by omega) cost
  obtain ⟨i,j,lx,ly⟩ := intersection g.U g.blue_pos g.red_pos lo hi
  have eq :
      H a b c d i j + det a b c d = proj a b c d r + det a b (x*t) (y*t) := by
    unfold H proj
    rw [←addR,←addR]
    congr 1 <;> omega
  refine ⟨i,j,r,h,?_,by omega,by omega⟩
  intro k hk z
  apply s k hk
  rw [←eq,add_sub_swap]
  exact Int.dvd_add ((g.shift i j k).mpr z) g.period

end ILR.Joint.Kink
