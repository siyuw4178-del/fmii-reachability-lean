import ILR.Bounds.KinkResidue

namespace ILR.Joint.Kink
open Free
open Bridge (Slot red blue shade_len mstep lcmList list_spec list_pos slots slots_len)
open Direct (addR addL scaleR scaleL bound afford after_setup)
variable {a b c d i j k l n m x y r s t p q z g Z Y h D : Nat} {A B : Row} {K : Int}


theorem same_slot (ha : D.gcd a=1) (hd : 0<D)
    (x : (D:Int)∣K+(Z:Int)*i-(a:Int)*r)
    (y : (D:Int)∣K+(Z:Int)*j-(a:Int)*s)
    (eq : r/(D.gcd Z)=s/(D.gcd Z)) : r=s := by
  let G := D.gcd Z
  have hg : G.gcd a=1 := Nat.eq_one_of_dvd_one (by
    rw [←ha]
    exact Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left G a)
      (Nat.gcd_dvd_left D Z)) (Nat.gcd_dvd_right G a))
  have gl : (G:Int)∣D := Int.ofNat_dvd.mpr (Nat.gcd_dvd_left D Z)
  have gr : (G:Int)∣Z := Int.ofNat_dvd.mpr (Nat.gcd_dvd_right D Z)
  have f := Int.dvd_sub (Int.dvd_trans gl y) (Int.dvd_trans gl x)
  have b := Int.dvd_trans gr (Int.dvd_mul_right (Z:Int) ((j:Int)-i))
  rw [Int.mul_sub] at b
  have e := Int.dvd_sub f b
  have w : (G:Int)∣(a:Int)*((r:Int)-s) := by
    rw [Int.mul_sub,show (a:Int)*r-a*s =
      (K+(Z:Int)*j-(a:Int)*s-(K+(Z:Int)*i-(a:Int)*r))-(Z*j-Z*i) by omega]
    exact e
  apply same_residue (Nat.gcd_pos_of_pos_left _ hd) eq
  apply Int.natAbs_dvd_natAbs.mp
  apply cancel hg
  simpa only [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr w

def Fits (D Z : Nat) (K : Int) (a m cap : Nat) :=
  ∃ f : Nat → Nat, (∀ i, i<order D Z-1 → Hit D Z K a m (i+1) → f i<cap) ∧
    (∀ i j, i<j → j<order D Z-1 →
      Hit D Z K a m (i+1) → Hit D Z K a m (j+1) → f i≠f j)

theorem pack_unit (ha : D.gcd a=1) (hd : 0<D) (tiny : 4*m<D) :
    ∃ cap, Fits D Z K a m cap ∧ 4*cap < order D Z+4 := by
  classical
  let w := fun i => if h : Hit D Z K a m (i+1) then Classical.choose h else 0
  have hit (i : Nat) (h : Hit D Z K a m (i+1)) :
      w i<m ∧ (D:Int)∣K+(Z:Int)*(↑(i+1))-(a:Int)*w i := by
    unfold w
    rw [dif_pos h]
    exact Classical.choose_spec h
  refine ⟨m/(D.gcd Z)+1,⟨fun i => w i/(D.gcd Z),?_,?_⟩,?_⟩
  · intro i _ h
    apply (Nat.div_lt_iff_lt_mul (Nat.gcd_pos_of_pos_left Z hd)).mpr
    exact Nat.lt_trans (hit i h).1 ((Nat.div_lt_iff_lt_mul
      (Nat.gcd_pos_of_pos_left Z hd)).mp (Nat.lt_succ_self _))
  · intro i j ij small u v eq
    have e := same_slot ha hd (hit i u).2 (hit j v).2 eq
    have r := (hit i u).2
    rw [e] at r
    have t := Int.dvd_sub (hit j v).2 r
    apply apart (Z:=Z) hd (show i+1<j+1 by omega) (by omega)
    rw [show (Z:Int)*↑(j+1)-Z*↑(i+1)=
      (K+(Z:Int)*↑(j+1)-(a:Int)*w j)-(K+(Z:Int)*↑(i+1)-(a:Int)*w j) by omega]
    exact t
  have v : 4*(m/(D.gcd Z)) < order D Z := by
    apply Nat.lt_of_mul_lt_mul_right (a:=D.gcd Z)
    rw [pay,Nat.mul_assoc]
    have := Nat.div_mul_le_self m (D.gcd Z)
    omega
  omega

theorem pack_miss (miss : ¬(↑(D.gcd a):Int) ∣ K) :
    Fits D Z K a m (order D Z/2) := by
  refine ⟨fun i => i/2,fun i h _ => by change i/2<order D Z/2;omega, ?_⟩
  intro i j ij _ u v eq
  change i/2=j/2 at eq
  have e : j=i+1 := by omega
  subst j
  exact u.adjacent miss v

theorem pack_sum (fa : Fits D Z K a d i) (fb : Fits D Z K b c j)
    (all : ∀ x, 0<x → x<order D Z → Hit D Z K a d x ∨ Hit D Z K b c x) :
    order D Z-1 ≤ i+j := by
  classical
  obtain ⟨f,fl,fi⟩ := fa
  obtain ⟨g,gl,gi⟩ := fb
  let C := fun x => if Hit D Z K a d (x+1) then f x else i+g x
  have alt (x : Nat) (h : x<order D Z-1) := all (x+1) (by omega) (by omega)
  have nd : ((List.range (order D Z-1)).map C).Nodup := by
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
    intro x y hx hy lt eq
    have u := List.mem_range.mp hx
    have v := List.mem_range.mp hy
    unfold C at eq
    split at eq <;> rename_i lx <;> split at eq <;> rename_i ly
    · exact fi x y lt v lx ly eq
    · have := fl x u lx;omega
    · have := fl y v ly;omega
    · exact gi x y lt v ((alt x u).resolve_left lx) ((alt y v).resolve_left ly)
        (Nat.add_left_cancel eq)
  have z := Spectrum.len_sub (S:=List.range (i+j)) nd (by
    intro a e
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp e
    have u := List.mem_range.mp hx
    apply List.mem_range.mpr
    unfold C
    split <;> rename_i h
    · have := fl x u h;omega
    have := gl x u ((alt x u).resolve_left h);omega)
  rwa [List.length_map,List.length_range,List.length_range] at z

theorem bound_q (hd : 0<D) (tiny : 4*(d+c)<D)
    (ma : D.gcd a=1 ∨ ¬(↑(D.gcd a):Int) ∣ K)
    (mb : D.gcd b=1 ∨ ¬(↑(D.gcd b):Int) ∣ K)
    (all : ∀ i, 0<i → i<order D Z → Hit D Z K a d i ∨ Hit D Z K b c i) :
    order D Z≤8 := by
  rcases ma with f|f
  · obtain ⟨i,u,t⟩ := pack_unit (Z:=Z) (K:=K) f hd (show 4*d<D by omega)
    rcases mb with g|g
    · obtain ⟨j,v,y⟩ := pack_unit (Z:=Z) (K:=K) g hd (show 4*c<D by omega)
      have := pack_sum u v all
      omega
    have := pack_sum u (pack_miss g) all
    omega
  rcases mb with g|g
  · obtain ⟨j,v,y⟩ := pack_unit (Z:=Z) (K:=K) g hd (show 4*c<D by omega)
    have := pack_sum (pack_miss f) v all
    omega
  have := both_miss f g all
  omega

theorem guard_cost (hd : 0<D) (small : order D Z≤8) : D∣Z*840 := by
  apply (order_spec hd Z 840).mp
  have := positive hd Z
  generalize order D Z=q at *
  rcases (show q=1∨q=2∨q=3∨q=4∨q=5∨q=6∨q=7∨q=8 by omega) with
    e|e|e|e|e|e|e|e <;> rw [e] <;> decide

end ILR.Joint.Kink
