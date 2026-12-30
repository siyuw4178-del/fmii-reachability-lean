import ILR.Bounds.Structural

/-! A single cut controls relevant determinants.  A boundary witness
    only sees the gcd of the period parallel to its strip. -/
namespace ILR.Joint
variable {n D B P a b c d x y i j r s : Nat} {α β H X Y : Int}

theorem aligned (ha : 0<a) (hc : (a:Int)*Y = (b:Int)*X)
    (hx : ((Nat.gcd a b):Int) ∣ X) (hy : ((Nat.gcd a b):Int) ∣ Y) :
    ∃ k:Int, X=(a:Int)*k ∧ Y=(b:Int)*k := by
  have e := congrArg Int.natAbs hc
  simp [Int.natAbs_mul] at e
  have u := Int.natAbs_dvd_natAbs.mpr hx
  have v := Int.natAbs_dvd_natAbs.mpr hy
  simp at u v
  have w : (a:Int) ∣ X := Int.natAbs_dvd_natAbs.mp (by simpa using recover ha e u v)
  obtain ⟨k,hk⟩ := w
  rw [hk, Int.mul_left_comm (b:Int)] at hc
  exact ⟨k,hk,Int.eq_of_mul_eq_mul_left (by omega) hc⟩

def Strip (D a b x y : Nat) :=
  -(D:Int) ≤ form (-(b:Int)) a x y ∧ form (-(b:Int)) a x y ≤ D

def Cross (D a b c d x y : Nat) :=
  (D:Int) < form (-(b:Int)) a x y ∧ (D:Int) < form d (-(c:Int)) x y

theorem Signature.strip (sig : Signature n D P x y i j) (hu : a+b≤n) :
    Strip D a b x y ↔ Strip D a b i j := by
  unfold Strip
  have := (sig.signs (-(b:Int)) a D (by omega) (by omega) (by omega)).1
  have := (sig.signs (-(b:Int)) a (-(D:Int)) (by omega) (by omega) (by omega)).2
  omega

theorem Signature.cross (sig : Signature n D P x y i j) (hu : a+b≤n) (hv : c+d≤n) :
    Cross D a b c d x y ↔ Cross D a b c d i j := by
  unfold Cross
  have := (sig.signs (-(b:Int)) a D (by omega) (by omega) (by omega)).1
  have := (sig.signs d (-(c:Int)) D (by omega) (by omega) (by omega)).1
  omega

theorem Signature.freeze (sig : Signature n D P x y i j)
    (ha : -(n:Int)≤α ∧ α≤n) (hb : -(n:Int)≤β ∧ β≤n)
    (z : -(D:Int) ≤ form α β x y ∧ form α β x y ≤ D) :
    form α β i j = form α β x y := by
  have := sig.signs _ _ _ ha hb z
  omega

theorem Signature.modgcd (sig : Signature n (n*B) P x y i j) (h : a ∣ P) :
    (a:Int) ∣ ((i:Int)-x) ∧ (a:Int) ∣ ((j:Int)-y) := by
  have ux := sig.transport (α:=1) (β:=0) (H:=a) (form 1 0 x y)
    (by simpa using Int.ofNat_dvd.mpr h) (by simp) (by simp)
  have uy := sig.transport (α:=0) (β:=1) (H:=a) (form 0 1 x y)
    (by simp) (by simpa using Int.ofNat_dvd.mpr h) (by simp)
  simpa [form] using And.intro ux uy

theorem flip_form (c d x y : Nat) :
    form d (-(c:Int)) x y = -form (-(d:Int)) c x y := by
  simp only [form,Int.neg_mul]
  omega

theorem along_first {k : Int} (hx : (i:Int)-x=(a:Int)*k) (hy : (j:Int)-y=(b:Int)*k) :
    first c d r s i j = first c d r s x y + det a b c d*k := by
  calc
    _ = first c d r s x y + ((d:Int)*(i-x: Int)-(c:Int)*(j-y:Int)) := by
      simp only [first,form,Int.neg_mul,Int.mul_sub]; omega
    _ = _ := by
      rw [hx,hy]
      simp only [det,Int.sub_mul,Int.mul_sub,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

theorem along_second {k : Int} (hx : (i:Int)-x=(c:Int)*k) (hy : (j:Int)-y=(d:Int)*k) :
    second a b r s i j = second a b r s x y + det a b c d*k := by
  calc
    _ = second a b r s x y + ((a:Int)*(j-y:Int)-(b:Int)*(i-x:Int)) := by
      simp only [second,form,Int.neg_mul,Int.mul_sub]; omega
    _ = _ := by
      rw [hx,hy]
      simp only [det,Int.sub_mul,Int.mul_sub,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

theorem Signature.pair_cut (sig : Signature n (n*B) P x y i j)
    (hr : r+s ≤ B) (hu : a+b ≤ n) (hv : c+d ≤ n)
    (hp : 0 < det a b c d)
    (gu : Strip (n*B) a b x y → Nat.gcd a b ∣ P)
    (gv : Strip (n*B) c d x y → Nat.gcd c d ∣ P)
    (pay : Cross (n*B) a b c d x y → PairMod P a b c d)
    (h : Hit2 r s a b c d x y) : Hit2 r s a b c d i j := by
  obtain ⟨⟨pm,dm⟩,⟨pl,dl⟩⟩ := (cramer_iff hp).mp h
  have ap : 0<a := by
    apply Classical.byContradiction; intro z
    have e := Int.mul_nonneg (Int.ofNat_nonneg b) (Int.ofNat_nonneg c)
    simp [det,show a=0 by omega] at hp
    omega
  have dp : 0<d := by
    apply Classical.byContradiction; intro z
    have e := Int.mul_nonneg (Int.ofNat_nonneg b) (Int.ofNat_nonneg c)
    simp [det,show d=0 by omega] at hp
    omega
  have fu := offset (α:=-(b:Int)) (β:=a) (n:=n) hr (by omega) (by omega)
  have fv := offset (α:=d) (β:=-(c:Int)) (n:=n) hr (by omega) (by omega)
  have pl' : 0 ≤ second a b r s i j := by
    have := (sig.signs (-(b:Int)) a _ (by omega) (by omega) fu).2
    unfold second at pl ⊢; omega
  have pm' : 0 ≤ first c d r s i j := by
    have := (sig.signs d (-(c:Int)) _ (by omega) (by omega) fv).2
    unfold first at pm ⊢; omega
  by_cases hu' : form (-(b:Int)) a x y ≤ (n*B:Nat)
  · have z : Strip (n*B) a b x y := by unfold Strip; unfold second at pl; omega
    have e := sig.freeze (α:=-(b:Int)) (β:=a) (by omega) (by omega) z
    have hc : (a:Int)*(j-y:Int)=(b:Int)*(i-x:Int) := by
      simp only [form,Int.neg_mul,Int.mul_sub] at e ⊢; omega
    obtain ⟨dx,dy⟩ := sig.modgcd (gu z)
    obtain ⟨k,hx,hy⟩ := aligned ap hc dx dy
    refine (cramer_iff hp).mpr ⟨⟨pm',?_⟩,⟨pl',?_⟩⟩
    · rw [along_first hx hy]
      exact Int.dvd_add dm (Int.dvd_mul_right _ _)
    · unfold second; rw [e]; exact dl
  by_cases hv' : form d (-(c:Int)) x y ≤ (n*B:Nat)
  · have z : Strip (n*B) c d x y := by
      unfold Strip; unfold first at pm
      have := flip_form c d x y
      omega
    have e := sig.freeze (α:=-(d:Int)) (β:=c) (by omega) (by omega) z
    have hc : (d:Int)*(i-x:Int)=(c:Int)*(j-y:Int) := by
      simp only [form,Int.neg_mul,Int.mul_sub] at e ⊢; omega
    obtain ⟨dx,dy⟩ := sig.modgcd (gv z)
    rw [Nat.gcd_comm] at dx dy
    obtain ⟨k,hy,hx⟩ := aligned dp hc dy dx
    refine (cramer_iff hp).mpr ⟨⟨pm',?_⟩,⟨pl',?_⟩⟩
    · unfold first; rw [flip_form c d i j,e,← flip_form]; exact dm
    · rw [along_second hx hy]
      exact Int.dvd_add dl (Int.dvd_mul_right _ _)
  exact sig.pair hr hu hv hp (pay ⟨by omega,by omega⟩) h

theorem single_strip (hr : r+s ≤ B) (hu : a+b ≤ n) (h : Hit1 r s a b x y) :
    Strip (n*B) a b x y := by
  obtain ⟨k,rfl,rfl⟩ := h
  have := offset (α:=-(b:Int)) (β:=a) (n:=n) hr (by omega) (by omega)
  have e := (cramer_mul a b 0 1 r s k 0).2
  simp [second] at e
  unfold Strip; omega

end ILR.Joint
