import ILR.Bounds.RootShift

namespace ILR.Joint.Direct
open Free Bridge Spectrum
variable {a b c d i j k l n m x y r s t p q Y : Nat} {A B : Row} {L : List Nat}

/-- A nonempty set of at most m<p residues cannot be stable under
    translation by an integer prime to p. The presentation need not
    be injective. Witness i is a real slot number. -/
theorem outside (pr : Prime p) (ne : 0<m) (few : m<p) (nw : ¬p ∣ q)
    (f : Nat → Int) :
    ∃ i<m, ∀ j<m, ¬ (p:Int) ∣ f i + q - f j := by
  apply Classical.byContradiction
  intro all
  have next (i : Nat) (h : i<m) : ∃ j<m, (p:Int) ∣ f i + q - f j := by
    apply Classical.byContradiction
    intro bad
    exact all ⟨i,h,fun j l e => bad ⟨j,l,e⟩⟩
  have orbit (k : Nat) : ∃ i<m, (p:Int) ∣ f 0 + (q:Int)*k - f i := by
    induction k with
    | zero => exact ⟨0,ne,by simp⟩
    | succ k ih =>
      obtain ⟨i,h,g⟩ := ih
      obtain ⟨j,l,e⟩ := next i h
      refine ⟨j,l,?_⟩
      rw [Int.natCast_add,Int.mul_add,Int.natCast_one,Int.mul_one]
      have := Int.dvd_add g e
      rw [show f 0 + ((q:Int)*k+q) - f j =
        f 0 + (q:Int)*k - f i + (f i +q-f j) by omega]
      exact this
  let pick (k : Nat) := Classical.choose (orbit k)
  have spec (k : Nat) : pick k < m ∧ (p:Int) ∣ f 0 + (q:Int)*k - f (pick k) :=
    Classical.choose_spec (orbit k)
  have nd : ((List.range p).map pick).Nodup := by
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
    intro i j _ hj ij eq
    have j0 := List.mem_range.mp hj
    have hi := (spec i).2
    rw [eq] at hi
    have dv := Int.dvd_sub (spec j).2 hi
    have u : p ∣ q*(j-i) := by
      apply Int.ofNat_dvd.mp
      rw [Int.ofNat_mul,Int.ofNat_sub (by omega),Int.mul_sub]
      rw [show (q:Int)*j-(q:Int)*i =
        (f 0+(q:Int)*j-f (pick j))-(f 0+(q:Int)*i-f (pick j)) by omega]
      exact dv
    have := Nat.le_of_dvd (by omega) (strip pr nw u)
    omega
  have z := len_sub (S:=List.range m) nd (by
    intro a e
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp e
    exact List.mem_range.mpr (spec i).1)
  rw [List.length_map,List.length_range,List.length_range] at z
  omega


theorem addR (a b x y i j : Nat) :
    det a b (x+i) (y+j)=det a b x y+det a b i j := by
  simp only [det,Int.natCast_add,Int.mul_add];omega

theorem addL (x y i j c d : Nat) :
    det (x+i) (y+j) c d=det x y c d+det i j c d := by
  simp only [det,Int.natCast_add,Int.add_mul];omega

theorem scaleR (a b x y t : Nat) :
    det a b (x*t) (y*t)=det a b x y*(t:Int) := by
  simp only [det,Int.natCast_mul,Int.sub_mul,Int.mul_assoc]

theorem scaleL (x y c d t : Nat) :
    det (x*t) (y*t) c d=det x y c d*(t:Int) := by
  simp only [det,Int.natCast_mul,Int.sub_mul,Int.mul_assoc,
    Int.mul_comm,Int.mul_left_comm]

theorem bound (u : a+b≤n) (v : c+d≤n) : det a b c d ≤ (↑(n*n):Int) := by
  have := Nat.mul_le_mul (show a≤n by omega) (show d≤n by omega)
  rw [det,←Int.ofNat_mul,←Int.ofNat_mul]
  omega

theorem afford {f : Int} (h : 0<f) (t : Nat) : (t:Int)≤f*(t:Int) := by
  simpa using Int.mul_le_mul_of_nonneg_right (show 1≤f by omega) (Int.ofNat_nonneg t)

/-- Subtract any setup word of length ≤n, exactly, when t≥n².
    This is where both strict determinant inequalities are needed. -/
theorem after_setup (lo : 0<det a b x y) (hi : 0<det x y c d)
    (U : a+b≤n) (V : c+d≤n) (W : r+s≤n) (cost : n*n≤t) :
    ∃ i j, x*t=i+r ∧ y*t=j+s ∧ 0≤det a b i j ∧ 0≤det i j c d := by
  have hp : 0<x ∧ 0<y := by
    constructor
    · by_cases e : x=0
      · rw [det,←Int.ofNat_mul,←Int.ofNat_mul,e,Nat.zero_mul] at hi
        omega
      omega
    by_cases e : y=0
    · rw [det,←Int.ofNat_mul,←Int.ofNat_mul,e,Nat.mul_zero] at lo
      omega
    omega
  have big := Nat.le_mul_of_pos_right n (show 0<n by
    have := strict_length lo;omega)
  have := Nat.le_mul_of_pos_left t hp.1
  have := Nat.le_mul_of_pos_left t hp.2
  have u : x*t=x*t-r+r := by omega
  have v : y*t=y*t-s+s := by omega
  refine ⟨_,_,u,v,?_⟩
  have l := scaleR a b x y t
  have h := scaleL x y c d t
  rw [u,v,addR] at l
  rw [u,v,addL] at h
  have := afford lo t
  have := afford hi t
  have := bound U W
  have := bound W V
  omega

def D (a b c d j : Nat) := det a b (j-front d c j) (front d c j)

/-- The directly bridged prefix projected to the left line.
    It includes a red step; the right-hand suffix is measured backwards. -/
def H (a b c d i j : Nat) :=
  det a b (front a b i+1+(j-front d c j)) (i-front a b i+front d c j)

def guard (a b c d p i j : Nat) :=
  ∀ r<d+c, ¬ (p:Int) ∣ H a b c d i j-D a b c d r

theorem residual_H (u : 0<a+b) (v : 0<d+c) (i j : Nat) :
    H a b c d i j =
    H a b c d (i%(a+b)) (j%(d+c)) + det a b c d*(↑(j/(d+c)):Int) := by
  obtain ⟨hr,hb⟩ := residual u i
  obtain ⟨hl,hg⟩ := residual v j
  have e : det a b a b=0 := by simp [det,Int.mul_comm]
  unfold H
  rw [show front a b i+1+(j-front d c j) =
    (front a b (i%(a+b))+1+(j%(d+c)-front d c (j%(d+c))))+
    a*(i/(a+b))+c*(j/(d+c)) by omega,
    show i-front a b i+front d c j =
    (i%(a+b)-front a b (i%(a+b))+front d c (j%(d+c)))+
    b*(i/(a+b))+d*(j/(d+c)) by omega,addR,addR,scaleR,scaleR,e,Int.zero_mul,Int.add_zero]

end ILR.Joint.Direct
