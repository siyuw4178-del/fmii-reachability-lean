import ILR.Bounds.Truncation

namespace ILR.Joint.Free.Binomial
variable {a b c d n L : Nat}

/-- Pascal's array in a rectangular indexing scheme. -/
def choose : Nat → Nat → Nat
  | 0,_ => 1
  | _+1,0 => 1
  | u+1,v+1 => choose u (v+1) + choose (u+1) v

def fact : Nat → Nat
  | 0 => 1
  | u+1 => (u+1)*fact u

theorem fact_succ (n : Nat) : fact (n+1)=(n+1)*fact n := rfl

theorem fpos (n : Nat) : 0<fact n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (by omega) ih

theorem pascal (a b : Nat) : choose a b * fact a * fact b = fact (a+b) := by
  induction a generalizing b with
  | zero => simp [fact,choose]
  | succ a ih =>
    induction b with
    | zero => simp [fact,choose]
    | succ b ib =>
      have h := ih (b+1)
      rw [show a+(b+1)=a+b+1 by omega] at h
      rw [show a+1+b=a+b+1 by omega] at ib
      calc
        _ = (a+1)*(choose a (b+1)*fact a*fact (b+1)) +
            (b+1)*(choose (a+1) b*fact (a+1)*fact b) := by
            rw [choose,fact_succ a,fact_succ b]
            rw [Nat.add_mul,Nat.add_mul]
            simp only [Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm]
        _ = _ := by
          rw [ib,h,← Nat.add_mul,show a+1+(b+1)=a+b+1+1 by omega,fact_succ (a+b+1)]

theorem pos (a b : Nat) : 0<choose a b := by
  by_cases h : choose a b = 0
  · have := fpos (a+b)
    rw [← pascal,h,Nat.zero_mul,Nat.zero_mul] at this
    omega
  omega

theorem upper (a b : Nat) : choose a b ≤ 2^(a+b) := by
  induction a generalizing b with
  | zero => simp [choose];exact Nat.pow_pos (by decide)
  | succ a ih =>
    induction b with
    | zero => simp [choose];exact Nat.pow_pos (by decide)
    | succ b ib =>
      have h := ih (b+1)
      rw [show a+(b+1)=a+1+b by omega] at h
      rw [choose,show a+1+(b+1)=a+1+b+1 by omega,Nat.pow_succ];omega

/-- The auxiliary denominator is (a+b+1)!/(a! b!). -/
def denom (a b : Nat) := (a+b+1)*choose a b

theorem den_fact (a b : Nat) : denom a b * fact a * fact b = fact (a+b+1) := by
  rw [denom,Nat.mul_assoc,Nat.mul_assoc,← Nat.mul_assoc (choose a b),pascal,fact_succ (a+b)]

theorem den_left (a b : Nat) : (a+1)*denom (a+1) b = (a+b+2)*denom a b := by
  apply Nat.mul_right_cancel (fpos b)
  apply Nat.mul_right_cancel (fpos a)
  have hs := den_fact (a+1) b
  rw [fact_succ a,show a+1+b+1=a+b+2 by omega,fact_succ (a+b+1),← den_fact a b] at hs
  simpa only [Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using hs

theorem den_flip (a b : Nat) : (a+1)*denom (a+1) b = (b+1)*denom a (b+1) := by
  apply Nat.mul_right_cancel (fpos b)
  apply Nat.mul_right_cancel (fpos a)
  have hs := den_fact (a+1) b
  rw [fact_succ a,show a+1+b+1=a+(b+1)+1 by omega,← den_fact a (b+1),fact_succ b] at hs
  simpa only [Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using hs

theorem denom_dvd (a b : Nat) (h : a+b+1≤n) : denom a b ∣ period n := by
  induction a generalizing b with
  | zero =>
    simpa [denom,choose] using period_dvd (w:=b+1) (h:=n) (by omega) (by omega)
  | succ a ih =>
    obtain ⟨u,hu⟩ := ih b (by omega)
    obtain ⟨v,hv⟩ := ih (b+1) (by omega)
    refine ⟨u-v,Nat.eq_of_mul_eq_mul_left (show 0<a+1 by omega) ?_⟩
    rw [← Nat.mul_assoc,Nat.mul_sub,den_left,Nat.mul_assoc,← hu]
    have z : (a+b+2)*denom a b*v = (b+1)*period n := by
      rw [← den_left,den_flip,Nat.mul_assoc,← hv]
    rw [z,← Nat.sub_mul,show a+b+2-(b+1)=a+1 by omega]

/-- Splitting the product of the upper block at d=A+a+1. -/
theorem central (A a b : Nat) :
    choose A (a+b+1) * denom a b =
      (A+a+1) * (choose A a * choose (A+a+1) b) := by
  apply Nat.mul_right_cancel (fpos A)
  apply Nat.mul_right_cancel (fpos a)
  apply Nat.mul_right_cancel (fpos b)
  calc
    _ = choose A (a+b+1)*fact A*(denom a b*fact a*fact b) := by ac_rfl
    _ = fact (A+(a+b+1)) := by rw [den_fact,pascal]
    _ = choose (A+a+1) b*fact (A+a+1)*fact b := by rw [pascal];congr 1;omega
    _ = _ := by
      rw [fact_succ (A+a),← pascal A a]
      ac_rfl

theorem shift_dvd (A B : Nat) (lo : A<d) (hi : d ≤ A+B) :
    d ∣ choose A B * period B := by
  let a := d-A-1
  let b := A+B-d
  have m : d=A+a+1 := by unfold a;omega
  have p : B=a+b+1 := by unfold a b;omega
  have := central A a b
  rw [← p,← m] at this
  have dvd : d ∣ choose A B * denom a b := by rw [this];exact Nat.dvd_mul_right _ _
  exact Nat.dvd_trans dvd (Nat.mul_dvd_mul_left _ (denom_dvd a b (by omega)))

theorem covers (h : ∀ k, 0<k → k≤n → k∣L) : period n ∣ L := by
  induction n with
  | zero => simp [period]
  | succ n ih =>
    rw [period]
    exact Nat.lcm_dvd (ih fun k p q => h _ p (by omega)) (h (n+1) (by omega) (by omega))

theorem split_div (h : b≤a) : period (a+b) ∣ choose a b * period a := by
  apply covers
  intro d pos le
  by_cases z : d≤a
  · exact Nat.dvd_trans (period_dvd pos z) (Nat.dvd_mul_left _ _)
  have lo : period b ∣ period a := covers fun k p f => period_dvd p (by omega)
  exact Nat.dvd_trans (shift_dvd a b (by omega) le) (Nat.mul_dvd_mul_left _ lo)

/-- A fully elementary form of Chebyshev's upper bound. -/
theorem period_le (n : Nat) : period n ≤ 2^(3*n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases z : n≤1
    · rcases (show n=0 ∨ n=1 by omega) with rfl|rfl <;> decide
    let a := (n+1)/2
    let b := n/2
    have hb : b≤a := by unfold a b;omega
    have p : a<n := by unfold a;omega
    have eq : a+b=n := by unfold a b;omega
    have sz : n+3*a≤3*n := by unfold a;omega
    have q := Nat.le_of_dvd (Nat.mul_pos (pos _ _) (period_pos _)) (split_div hb)
    have bound := Nat.le_trans q (Nat.mul_le_mul (upper _ _) (ih a p))
    rw [eq,← Nat.pow_add] at bound
    exact Nat.le_trans bound (Nat.pow_le_pow_right (by decide) sz)

end ILR.Joint.Free.Binomial
