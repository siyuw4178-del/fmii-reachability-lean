import ILR.Bounds.ThinDyad

namespace ILR.Joint.Kink
open Free
open Bridge (Slot red blue shade_len mstep lcmList list_spec list_pos slots slots_len)
open Direct (addR addL scaleR scaleL bound afford after_setup)
variable {a b c d i j k l n m x y r s t p q z g Z Y h D : Nat} {A B : Row} {K : Int}

def order (D Z : Nat) := D/(D.gcd Z)

theorem pay (D Z : Nat) : order D Z * D.gcd Z = D := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)

theorem positive (hd : 0<D) (Z : Nat) : 0<order D Z :=
  Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ hd)

theorem cancel (hg : g.gcd a=1) (h : g∣a*b) : g∣b := by
  have d := Nat.dvd_gcd (Nat.dvd_mul_right g b) h
  rwa [Nat.gcd_mul_right,hg,Nat.one_mul] at d

theorem order_spec (hd : 0<D) (Z n : Nat) : order D Z∣n ↔ D∣Z*n := by
  have hp := Nat.gcd_pos_of_pos_left Z hd
  constructor
  · intro h
    have v := Nat.mul_dvd_mul h (Nat.gcd_dvd_right D Z)
    rwa [pay,Nat.mul_comm n] at v
  intro h
  have k := Nat.dvd_gcd (Nat.dvd_mul_right D n) h
  rw [Nat.gcd_mul_right] at k
  apply Nat.dvd_of_mul_dvd_mul_right hp
  rwa [pay,Nat.mul_comm n]

theorem apart (hd : 0<D) (hi : i<j) (hj : j<order D Z) :
    ¬ (D:Int) ∣ (Z:Int)*j - (Z:Int)*i := by
  intro h
  have g : D ∣ Z*(j-i) := by
    apply Int.ofNat_dvd.mp
    rwa [Int.ofNat_mul,Int.ofNat_sub (Nat.le_of_lt hi),Int.mul_sub]
  have := Nat.le_of_dvd (by omega : 0<j-i) ((order_spec hd Z (j-i)).mpr g)
  omega

def Hit (D Z : Nat) (K : Int) (a m i : Nat) : Prop :=
  ∃ j<m, (D:Int) ∣ K+(Z:Int)*i-(a:Int)*j

theorem Hit.reduce (h : Hit D Z K a m i) :
    (↑(D.gcd a):Int) ∣ K+(Z:Int)*i := by
  obtain ⟨j,_,d⟩ := h
  have s := Int.dvd_add (Int.dvd_trans (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left D a)) d)
    (Int.dvd_trans (Int.ofNat_dvd.mpr (Nat.gcd_dvd_right D a)) (Int.dvd_mul_right _ (j:Int)))
  rwa [Int.sub_add_cancel] at s

theorem Hit.adjacent (miss : ¬(↑(D.gcd a):Int) ∣ K)
    (h : Hit D Z K a m i) (g : Hit D Z K a m (i+1)) : False := by
  have u := g.reduce
  rw [Int.natCast_add,Int.natCast_one,Int.mul_add,Int.mul_one,←Int.add_assoc] at u
  have d := Int.dvd_sub u h.reduce
  rw [show K+(Z:Int)*i+Z-(K+Z*i)=Z by omega] at d
  have t := Int.dvd_sub h.reduce (Int.dvd_trans d (Int.dvd_mul_right _ (i:Int)))
  exact miss (by rwa [Int.add_sub_cancel] at t)

theorem Hit.double (miss : ¬(↑(D.gcd a):Int) ∣ K)
    (h : Hit D Z K a m 2) (g : Hit D Z K a m 4) : False := by
  have v := g.reduce
  have e := h.reduce
  have t := Int.dvd_sub e (Int.dvd_sub v e)
  change (↑(D.gcd a):Int) ∣ K+(Z:Int)*2-(K+Z*4-(K+Z*2)) at t
  apply miss
  rwa [show K+(Z:Int)*2-(K+Z*4-(K+Z*2))=K by omega] at t

theorem both_miss (ma : ¬(↑(D.gcd a):Int) ∣ K) (mb : ¬(↑(D.gcd b):Int) ∣ K)
    (allHits : ∀ i, 0<i → i<order D Z → Hit D Z K a d i ∨ Hit D Z K b c i) :
    order D Z≤4 := by
  apply Nat.le_of_not_lt
  intro bad
  have v2 := allHits 2 (by decide) (by omega)
  have v3 := allHits 3 (by decide) (by omega)
  have v4 := allHits 4 (by decide) (by omega)
  rcases v2 with l|r
  · have b3 := v3.resolve_left (l.adjacent ma)
    exact l.double ma (v4.resolve_right (b3.adjacent mb))
  have a3 := v3.resolve_right (r.adjacent mb)
  exact r.double mb (v4.resolve_left (a3.adjacent ma))

theorem same_bucket (gp : 0<g) (h : i/g=j/g) (e : i≤j) : j-i<g := by
  have k := Nat.div_mul_le_self i g
  have w := (Nat.div_lt_iff_lt_mul gp).mp (show j/g<i/g+1 by omega)
  rw [Nat.succ_mul] at w
  omega

theorem same_residue (gp : 0<g) (h : i/g=j/g)
    (e : (g:Int)∣(i:Int)-j) : i=j := by
  have b : (↑g:Int) ∣ (j:Int)-i := by
    rw [←Int.neg_sub];exact Int.dvd_neg.mpr e
  rcases Nat.lt_trichotomy i j with x|x|x
  · have r : g∣ j-i := Int.ofNat_dvd.mp (by rwa [Int.ofNat_sub (Nat.le_of_lt x)])
    have := Nat.le_of_dvd (by omega : 0<j-i) r
    have := same_bucket gp h (Nat.le_of_lt x)
    omega
  · exact x
  have r : g∣ i-j := Int.ofNat_dvd.mp (by rwa [Int.ofNat_sub (Nat.le_of_lt x)])
  have := Nat.le_of_dvd (by omega : 0<i-j) r
  have := same_bucket gp h.symm (Nat.le_of_lt x)
  omega

end ILR.Joint.Kink
