import ILR.Bounds.PrevisitFastDyad

/-! # A single right word supporting several near-label holes
The minimum envelope at time j is a choice of reverse red coordinate x.
It includes the lower mechanical line and all constraints from the
preceding near-Farey intervals. This is a pointwise construction instead
of enumerating or sorting rationals. It makes the separation argument
independent of the number of retained prime labels. -/
namespace ILR.Joint.Previsit.Reset
open Free Spectrum
variable {a b c d i j k l n m x y r s t p q z h f g B Y K U V X : Nat}


def Above (B d t h m : Nat) : Prop :=
  0 < m ∧ m ≤ B ∧ h ≤ m ∧ m*t < h*d ∧ 4*(B*(h*d-m*t)) < d

def Below (B d t h m : Nat) : Prop :=
  0 < m ∧ m ≤ B ∧ h ≤ m ∧ h*d < m*t ∧ 4*(B*(m*t-h*d)) < d

/-- An earlier high branch at t'≤t+1 cannot have strictly greater
slope than the low branch at t. The one-step overlap is essential. -/
theorem gap (sz : 4*(B*B) < d) (hi : Above B d s f n)
    (lo : Below B d t h m) (order : s≤t+1) : m*f≤n*h := by
  obtain ⟨_,nb,_,nr,nc⟩ := hi
  obtain ⟨_,mb,_,mr,mc⟩ := lo
  have q := Nat.mul_le_mul_left (m*n) order
  rw [Nat.mul_succ] at q
  have c1 := Nat.mul_le_mul_right (f*d-n*s) mb
  have c2 := Nat.mul_le_mul_right (m*t-h*d) nb
  rw [Nat.mul_sub,←Nat.mul_assoc,←Nat.mul_assoc] at c1
  rw [Nat.mul_sub,←Nat.mul_assoc,←Nat.mul_assoc,Nat.mul_comm n m] at c2
  have small := Nat.mul_le_mul mb nb
  apply Nat.le_of_not_lt
  intro e
  have more := Nat.mul_le_mul_right d e
  rw [Nat.succ_mul] at more
  omega

def Fits (c d B j x : Nat) : Prop :=
  j≤x+d ∧
  (∀ s, s<j-x → s*c<x*d+d) ∧
  (∀ t, 0<t → t≤j-x → ∀ f n, Above B d t f n → d+t*c≤x*d ∨ f*c≤n*x)

theorem fits_self (c d B j : Nat) : Fits c d B j j :=
  ⟨by omega, fun _ h => by omega, fun _ h e => by omega⟩

noncomputable def pen (c d B j : Nat) :=
  Classical.choose (least_exists _ (fits_self c d B j))

theorem drawn (c d B j : Nat) : Fits c d B j (pen c d B j) :=
  (Classical.choose_spec (least_exists _ (fits_self c d B j))).1

theorem least_pen (can : Fits c d B j x) : pen c d B j≤x :=
  (Classical.choose_spec (least_exists _ (fits_self c d B j))).2 x can

theorem pen_le (c d B j : Nat) : pen c d B j ≤ j :=
  least_pen (fits_self _ _ _ _)

theorem pen_cap (pd : 0<d) (l : j≤c+d) : pen c d B j ≤ c := by
  apply least_pen
  refine ⟨l,?_,?_⟩
  · intro s st
    have z := Nat.mul_le_mul_right c (show s≤d by omega)
    rw [Nat.mul_comm d c] at z
    omega
  intro t _ _ f n hi
  exact Or.inr (Nat.mul_le_mul_right c hi.2.2.1)

@[simp] theorem pen_zero (c d B : Nat) : pen c d B 0=0 :=
  Nat.eq_zero_of_le_zero (pen_le _ _ _ _)

theorem pen_end (pd : 0<d) : pen c d B (c+d)=c := by
  have := (drawn c d B (c+d)).1
  have := pen_cap (B:=B) pd (Nat.le_refl (c+d))
  omega

theorem pen_step (c d B j : Nat) :
    pen c d B j≤pen c d B (j+1) ∧ pen c d B (j+1)≤pen c d B j+1 := by
  constructor
  · obtain ⟨l,k,w⟩ := drawn c d B (j+1)
    exact least_pen ⟨by omega,fun s h => k s (by omega),fun t e h => w t e (by omega)⟩
  obtain ⟨l,k,w⟩ := drawn c d B j
  apply least_pen
  refine ⟨by omega,?_,?_⟩
  · intro s hl
    have := k s (by omega)
    rw [Nat.succ_mul];omega
  intro t lo hi f n g
  have := w t lo (by omega) f n g
  rw [Nat.succ_mul,Nat.mul_succ];omega

theorem neg_band (v : 0<c+d) (e : x=pen c d B j) (l : t=j-x) :
    t*c<x*d+(c+d) := by
  by_cases k : t=0
  · rw [k,Nat.zero_mul];omega
  have w := drawn c d B j
  rw [←e] at w
  have := w.2.1 (t-1) (by omega)
  rw [Nat.sub_mul,Nat.one_mul] at this
  omega

theorem pos_band (v : 0<c+d) (pd : 0<d) (e : x=pen c d B j)
    (l : t=j-x) (cap : j≤c+d) : x*d<t*c+2*(c+d) := by
  apply Nat.lt_of_not_le
  intro bad
  have px : 0<x := by
    by_cases z : x=0
    · rw [z,Nat.zero_mul] at bad;omega
    omega
  have p := pen_cap (B:=B) pd cap
  have r := pen_le c d B j
  have td : t<d := by
    apply Nat.lt_of_not_le
    intro g
    have h := Nat.mul_le_mul (show x≤c by omega) g
    rw [Nat.mul_comm c t] at h;omega
  have prev : (x-1)*d+d=x*d := by
    rw [←Nat.succ_mul, show (x-1).succ=x by omega]
  have test : Fits c d B j (x-1) := by
    refine ⟨by omega,?_,?_⟩
    · intro s h
      have := Nat.mul_le_mul_right c (show s≤t by omega)
      omega
    intro s _ h f n _
    have h := Nat.mul_le_mul_right c (show s≤t+1 by omega)
    rw [Nat.succ_mul] at h
    left;omega
  have := least_pen test
  omega

theorem low_pen (sz : 4*(B*B)<d)
    (e : x=pen c d B j) (l : t=j-x) (td : t<d) (lo : Below B d t h m)
    (ahead : t*c+d < x*d) : m*x≤h*c+m := by
  apply Nat.le_of_not_lt
  intro far
  have px : 0<x := by
    by_cases z : x=0
    · rw [z,Nat.mul_zero] at far;omega
    omega
  have r := pen_le c d B j
  have prev : (x-1)*d+d=x*d := by
    rw [←Nat.succ_mul, show (x-1).succ=x by omega]
  have test : Fits c d B j (x-1) := by
    refine ⟨by omega,?_,?_⟩
    · intro s h
      have := Nat.mul_le_mul_right c (show s≤t by omega)
      omega
    intro s _ h' f n hi
    right
    have g := gap sz hi lo (by omega)
    have g1 := Nat.mul_le_mul_right c g
    have g2 := Nat.mul_le_mul_left n (show h*c≤m*(x-1) by
      rw [Nat.mul_sub, Nat.mul_one];omega)
    rw [Nat.mul_assoc,Nat.mul_assoc] at g1
    rw [←Nat.mul_assoc n m,Nat.mul_comm n m,Nat.mul_assoc] at g2
    exact Nat.le_of_mul_le_mul_left (Nat.le_trans g1 g2) lo.1
  have := least_pen test
  omega

theorem pen_axis (sz : 4*(B*B)<d) (e : x=pen c d B j)
    (l : j-x=0) : x=0 := by
  apply Nat.eq_zero_of_le_zero
  by_cases p : 0<x
  · have := pen_le c d B j
    have test : Fits c d B j (x-1) := by
      refine ⟨by omega,?_,?_⟩
      · intro s h
        rw [show s=0 by omega,Nat.zero_mul];omega
      intro s _ hs f n hi
      obtain ⟨pn,nb,_,hl,he⟩ := hi
      rw [show s=1 by omega,Nat.mul_one] at hl he
      have pf : 0<f := by
        by_cases z : f=0
        · rw [z,Nat.zero_mul] at hl;omega
        omega
      have f0 := Nat.le_mul_of_pos_left d pf
      have b0 := Nat.le_mul_of_pos_right B (show 0<B by omega)
      have r := Nat.le_mul_of_pos_left (f*d-n) (show 0<B by omega)
      omega
    have := least_pen test
    omega
  omega

end ILR.Joint.Previsit.Reset
