import ILR.Bounds.Joint

/-! Integer-only Cramer test for two independent periods.
    The determinant and both numerators use signed arithmetic. -/
namespace ILR.Joint
variable {a b c d r s x y i j k l n D P B : Nat} {α β H : Int}

def det (a b c d : Nat) : Int := (a:Int)*d-b*c

def first (c d r s x y : Nat) : Int := form d (- (c:Int)) x y - form d (- (c:Int)) r s
def second (a b r s x y : Nat) : Int := form (- (b:Int)) a x y - form (- (b:Int)) a r s

theorem cramer_mul (a b c d r s k l : Nat) :
    first c d r s (r+a*k+c*l) (s+b*k+d*l) = det a b c d*k ∧
    second a b r s (r+a*k+c*l) (s+b*k+d*l) = det a b c d*l := by
  simp only [first,second,det,form,Int.ofNat_add,Int.ofNat_mul,
    Int.mul_add,Int.add_mul,Int.sub_mul,Int.mul_neg,Int.neg_mul,Int.mul_comm,Int.mul_assoc,Int.mul_left_comm]
  omega

theorem cramer_back (a b c d r s x y : Nat) :
    (a:Int)*first c d r s x y+c*second a b r s x y = det a b c d*((x:Int)-r) ∧
    (b:Int)*first c d r s x y+d*second a b r s x y = det a b c d*((y:Int)-s) := by
  simp only [first,second,det,form,Int.mul_sub,Int.sub_mul,Int.mul_add,
    Int.add_mul,Int.mul_neg,Int.neg_mul,Int.mul_comm,Int.mul_assoc,Int.mul_left_comm]
  omega

def NNmultiple (T z : Int) := 0 ≤ z ∧ T ∣ z

theorem coeff {T z : Int} (hp : 0 < T) (h : NNmultiple T z) :
    ∃ k : Nat, z = T*k := by
  obtain ⟨hz,t,rfl⟩ := h
  have pos : 0 ≤ t := by
    by_cases h : t<0
    · have := Int.mul_neg_of_pos_of_neg hp h
      omega
    omega
  exact ⟨t.toNat, by rw [Int.toNat_of_nonneg pos]⟩

theorem collapse {T : Int} (hp : 0<T)
    (h : (a:Int)*(T*k) + c*(T*l) = T*((x:Int)-r)) :
    x = r+a*k+c*l := by
  rw [Int.mul_left_comm, Int.mul_left_comm (c:Int),← Int.mul_add] at h
  have t := Int.eq_of_mul_eq_mul_left (by omega) h
  rw [← Int.ofNat_mul,← Int.ofNat_mul] at t
  omega

def Hit2 (r s a b c d x y : Nat) :=
  ∃ k l : Nat, x = r+a*k+c*l ∧ y = s+b*k+d*l

def Hit1 (r s a b x y : Nat) :=
  ∃ k : Nat, x = r+a*k ∧ y = s+b*k

theorem cramer_iff (hp : 0 < det a b c d) :
    Hit2 r s a b c d x y ↔ NNmultiple (det a b c d) (first c d r s x y) ∧
                              NNmultiple (det a b c d) (second a b r s x y) := by
  constructor
  · rintro ⟨k,l,rfl,rfl⟩
    obtain ⟨p,q⟩ := cramer_mul a b c d r s k l
    rw [p,q]
    exact ⟨⟨Int.mul_nonneg (by omega) (Int.ofNat_nonneg k),k,rfl⟩,
           ⟨Int.mul_nonneg (by omega) (Int.ofNat_nonneg l),l,rfl⟩⟩
  · rintro ⟨p,q⟩
    obtain ⟨k,hk⟩ := coeff hp p
    obtain ⟨l,hl⟩ := coeff hp q
    obtain ⟨hx,hy⟩ := cramer_back a b c d r s x y
    rw [hk,hl] at hx hy
    exact ⟨k,l,collapse hp hx,collapse hp hy⟩

theorem one_red (ha : 0 < a) :
    Hit1 r s a b x y ↔ Hit2 r s a b 0 1 x y ∧ second a b r s x y = 0 := by
  constructor
  · rintro ⟨k,rfl,rfl⟩
    exact ⟨⟨k,0,by simp,by simp⟩,by simpa using (cramer_mul a b 0 1 r s k 0).2⟩
  · rintro ⟨⟨k,l,rfl,rfl⟩,hz⟩
    rw [(cramer_mul a b 0 1 r s k l).2] at hz
    have t : l=0 := (Nat.mul_eq_zero.mp
      (show a*l=0 by simp [det] at hz; rw [← Int.ofNat_mul] at hz; omega)).resolve_left (by omega)
    exact ⟨k,by simp [t],by simp [t]⟩

theorem one_blue (hb : 0 < b) :
    Hit1 r s a b x y ↔ Hit2 r s 1 0 a b x y ∧ first a b r s x y = 0 := by
  constructor
  · rintro ⟨k,rfl,rfl⟩
    exact ⟨⟨0,k,by simp,by simp⟩,by simpa using (cramer_mul 1 0 a b r s 0 k).1⟩
  · rintro ⟨⟨k,l,rfl,rfl⟩,hz⟩
    rw [(cramer_mul 1 0 a b r s k l).1] at hz
    have t : k=0 := (Nat.mul_eq_zero.mp
      (show b*k=0 by simp [det] at hz; rw [← Int.ofNat_mul] at hz; omega)).resolve_left (by omega)
    exact ⟨l,by simp [t],by simp [t]⟩

end ILR.Joint
