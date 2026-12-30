import ILR.Bounds.KinkDyad

namespace ILR.Joint.Tail
open Free Spectrum
open Bridge (Slot red blue shade_len mstep lcmList list_spec list_pos slots slots_len
  front front_zero front_bound aligned_prefix residual color_step ramp front_step)
open Direct (addR addL scaleR scaleL bound afford after_setup)
open Kink (order pay positive cancel order_spec)
variable {a b c d i j k l n m x y r s t p q z g Z Y h D U V : Nat} {A B : Row} {K : Int}

variable {f : Nat → Int}

/-- All translated projection residues are already occupied. -/
def Frozen (D V Z : Nat) (f : Nat → Int) :=
  ∀ r<V, ∃ s<V, (D:Int) ∣ f r + Z - f s

theorem bezout (a b : Nat) :
    ∃ x y : Int, (a.gcd b:Int)=a*x+b*y := by
  induction a,b using Nat.gcd.induction with
  | H0 b => exact ⟨0,1,by simp⟩
  | H1 a b _ ih =>
    obtain ⟨x,y,e⟩ := ih
    refine ⟨y-(↑(b/a):Int)*x,x,?_⟩
    rw [Nat.gcd_rec,e,Int.mul_sub,←Int.mul_assoc]
    have h := congrArg (fun n : Nat => (n:Int)*x) (Nat.mod_add_div b a)
    simp only [Int.natCast_add,Int.ofNat_mul,Int.add_mul] at h
    omega

theorem Frozen.iter (ok : Frozen D V Z f) (r : Nat) (h : r<V) (k : Nat) :
    ∃ s<V, (D:Int) ∣ f r + (Z:Int)*k - f s := by
  induction k with
  | zero => exact ⟨r,h,by simp⟩
  | succ k ih =>
    obtain ⟨i,hi,u⟩ := ih
    obtain ⟨j,hj,v⟩ := ok i hi
    refine ⟨j,hj,?_⟩
    rw [Int.natCast_add,Int.natCast_one,Int.mul_add,Int.mul_one]
    have t := Int.dvd_add u v
    rwa [show f r + (Z:Int)*k - f i + (f i+Z-f j) = f r+(Z*k+Z)-f j by omega] at t

theorem Frozen.step (pd : 0<D) (ok : Frozen D V Z f)
    (r : Nat) (h : r<V) (d : Nat) :
    ∃ s<V, (D:Int) ∣ f r + (↑(D.gcd Z):Int)*d - f s := by
  obtain ⟨a,b,e⟩ := bezout D Z
  let v := b*d
  let k := (v%D).toNat
  have hk : (k:Int)=v%D := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  obtain ⟨s,hs,c⟩ := ok.iter _ h k
  have sub : (D:Int) ∣ v - (k:Int) := by
    rw [hk,Int.dvd_iff_emod_eq_zero,←Int.emod_eq_emod_iff_emod_sub_eq_zero,Int.emod_emod]
  have mul : (D:Int) ∣ (↑(D.gcd Z):Int)*d - Z*k := by
    rw [e,Int.add_mul,Int.mul_assoc,Int.mul_assoc,Int.add_sub_assoc,←Int.mul_sub]
    exact Int.dvd_add (Int.dvd_mul_right _ _) (Int.dvd_trans sub (Int.dvd_mul_left _ _))
  refine ⟨s,hs,?_⟩
  have t := Int.dvd_add c mul
  rwa [show f r + (Z:Int)*k - f s + (↑(D.gcd Z)*d-Z*k) =
        f r+↑(D.gcd Z)*d-f s by omega] at t

theorem Frozen.gap (pd : 0<D) (ok : Frozen D V Z f)
    (hole : ∀ s<V, ¬(D:Int) ∣ (d:Int)-f s)
    (trail : ∀ j≤z, ∃ s<V, f s= -((j:Int)*d))
    (tiny : D≤Y*z) : order D Z≤Y := by
  apply Nat.le_of_not_lt
  intro big
  let g := D.gcd Z
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ pd
  have ge : g≤z := by
    have h := Nat.mul_lt_mul_of_pos_right big gp
    rw [show order D Z*g = D by exact pay D Z] at h
    exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le h tiny))
  obtain ⟨r,hr,e⟩ := trail (g-1) (by omega)
  obtain ⟨s,hs,h⟩ := ok.step pd _ hr d
  change (D:Int) ∣ f r + (g:Int)*d - f s at h
  rw [e,Int.ofNat_sub gp,Int.natCast_one,Int.sub_mul,Int.one_mul] at h
  exact hole s hs (by simpa only [show -((g:Int)*d-d)+g*d=(d:Int) by omega] using h)

private theorem bycard {L S : List Nat} (nd : L.Nodup) (sub : L⊆S) (len : L.length=S.length) :
    L.Perm S := by
  induction L generalizing S with
  | nil =>
    have h : S=[] := List.eq_nil_of_length_eq_zero len.symm
    simp [h]
  | cons x L ih =>
    obtain ⟨hx,nn⟩ := List.nodup_cons.mp nd
    have h : x∈S := sub (List.mem_cons_self ..)
    apply List.Perm.trans _ (List.perm_cons_erase h).symm
    apply List.Perm.cons
    apply ih nn
    · intro i e
      have ne : i≠x := by rintro rfl;exact hx e
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem _ e))
    rw [List.length_erase_of_mem h,←len,List.length_cons];omega

private theorem perm_sum {L S : List Nat} (d : L.Perm S) : L.sum=S.sum := by
  induction d with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.sum_cons];omega
  | trans _ _ ih g => exact Eq.trans ih g

private theorem sum_mod (D Z : Nat) (L : List Nat) :
    (L.sum+Z*L.length)%D=((L.map (fun a => (a+Z)%D)).sum)%D := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.sum_cons,List.length_cons,List.map_cons,Nat.mul_add,Nat.mul_one]
    rw [show a+L.sum+(Z*L.length+Z)=(a+Z)+(L.sum+Z*L.length) by omega,
      Nat.add_mod (a+Z) (L.sum+Z*L.length),ih,Nat.add_mod_mod]

def residue (D : Nat) (f : Nat → Int) (i : Nat) := (f i%D).toNat

theorem residue_cast (pd : 0<D) (f : Nat → Int) (i : Nat) :
    (residue D f i:Int)=f i%D := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

theorem residue_small (pd : 0<D) (f : Nat → Int) (i : Nat) : residue D f i<D := by
  have := Int.emod_lt (f i) (b:=(D:Int)) (by omega)
  simp only [Int.natAbs_ofNat] at this
  unfold residue;omega

theorem Frozen.price (pd : 0<D) (ok : Frozen D V Z f)
    (bound : m≤V) (inject : ∀ i j, i<j → j<m → ¬(D:Int)∣ f i-f j) :
    ∃ t, m≤t ∧ t≤V ∧ D∣Z*t := by
  classical
  let X := (List.range V).map (residue D f)
  let S := (List.range D).filter (fun x => decide (x∈X))
  have mem {x : Nat} : x∈S ↔ x∈X := by
    simp only [S,List.mem_filter,List.mem_range,decide_eq_true_eq]
    refine ⟨And.right,fun e => ⟨?_,e⟩⟩
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp e
    exact residue_small pd f _
  have nd : S.Nodup := by
    apply List.Pairwise.filter
    exact List.nodup_range
  have small {x} (h : x∈S) : x<D := List.mem_range.mp (List.mem_filter.mp h).1
  have hi := Spectrum.len_sub (S:=X) nd (fun _ e => mem.mp e)
  rw [show X=(List.range V).map (residue D f) by rfl,List.length_map,List.length_range] at hi
  have low : ((List.range m).map (residue D f)).Nodup := by
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
    intro i j _ b lt e
    apply inject _ _ lt (List.mem_range.mp b)
    rw [Int.dvd_iff_emod_eq_zero,←Int.emod_eq_emod_iff_emod_sub_eq_zero,
      ←residue_cast pd,←residue_cast pd,e]
  have lo := Spectrum.len_sub (S:=S) low (by
    intro x h
    obtain ⟨i,m',rfl⟩ := List.mem_map.mp h
    exact mem.mpr (List.mem_map.mpr ⟨i,List.mem_range.mpr
      (Nat.lt_of_lt_of_le (List.mem_range.mp m') bound),rfl⟩))
  rw [List.length_map,List.length_range] at lo
  refine ⟨S.length,lo,hi,?_⟩
  have pe : (S.map (fun x => (x+Z)%D)).Perm S := by
    apply bycard
    · apply List.pairwise_map.mpr
      refine List.Pairwise.imp_of_mem ?_ nd
      intro a b ha hb ne eq
      apply ne
      have e : (D:Int)∣ (a:Int)-b := by
        have j := congrArg (fun x : Nat => (x:Int)) eq
        simp only [Int.ofNat_emod,Int.natCast_add] at j
        rw [Int.dvd_iff_emod_eq_zero,
          show (a:Int)-b=(a+Z: Int)-(b+Z) by omega,
          ←Int.emod_eq_emod_iff_emod_sub_eq_zero]
        exact j
      exact Kink.same_residue pd (by rw [Nat.div_eq_of_lt (small ha),
        Nat.div_eq_of_lt (small hb)]) e
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (mem.mp hx)
      obtain ⟨j,hj,t⟩ := ok _ (List.mem_range.mp hi)
      apply mem.mpr
      refine List.mem_map.mpr ⟨j,List.mem_range.mpr hj,?_⟩
      apply Int.ofNat_inj.mp
      rw [Int.ofNat_emod,Int.natCast_add,residue_cast pd,residue_cast pd,Int.emod_add_emod]
      exact (Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
        (Int.dvd_iff_emod_eq_zero.mp t)).symm
    exact List.length_map _
  have e := sum_mod D Z S
  rw [perm_sum pe] at e
  have g := congrArg (fun x : Nat => (x:Int)) e
  simp only [Int.ofNat_emod,Int.natCast_add] at g
  apply Int.ofNat_dvd.mp
  rwa [Int.dvd_iff_emod_eq_zero,show (↑(Z*S.length):Int)=
    (S.sum:Int)+↑(Z*S.length)-S.sum by omega,←Int.emod_eq_emod_iff_emod_sub_eq_zero]

end ILR.Joint.Tail
