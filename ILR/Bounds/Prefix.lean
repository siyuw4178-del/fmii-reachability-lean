import ILR.Bounds.Truncation

/-! Discrete crossing for the lower-bound bridge. The first colour
    comes first in a prefix; the last colour comes first when read backwards. -/
namespace ILR.Joint.Bridge
variable {a b c d i j k n m x y r s : Nat}

/-- Number of leading-colour edges in i steps on a repeated word A^a B^b. -/
def front (a b i : Nat) := a*(i/(a+b)) + min a (i%(a+b))

theorem front_zero (a b : Nat) : front a b 0=0 := by simp [front]

theorem front_step (h : 0<a+b) (i : Nat) :
    front a b i ≤ front a b (i+1) ∧ front a b (i+1)≤front a b i+1 := by
  have lt := Nat.mod_lt i h
  have eq := Nat.mod_add_div i (a+b)
  let q := i/(a+b)
  have eq' : i%(a+b) + (a+b)*q = i := eq
  by_cases hi : i%(a+b)+1 < a+b
  · have div : (i+1)/(a+b) = q := by
      apply Nat.div_eq_of_lt_le
      · rw [Nat.mul_comm];omega
      · rw [Nat.succ_mul,Nat.mul_comm q];omega
    have rem : (i+1)%(a+b) = i%(a+b)+1 := by
      rw [Nat.mod_eq_sub_mul_div,div];omega
    unfold front
    rw [div,rem]
    unfold q;omega
  · have e : i+1=(a+b)*(q+1) := by rw [Nat.mul_succ];omega
    unfold front
    rw [e,Nat.mul_mod_right,Nat.mul_div_cancel_left _ h,Nat.mul_succ a]
    unfold q;omega

theorem front_bound (h : 0<a+b) (i : Nat) : front a b i≤i := by
  induction i with
  | zero => simp [front_zero]
  | succ i ih => have := front_step h i;omega

theorem aligned_prefix (a b i : Nat) : a*i ≤ (a+b)*front a b i := by
  have small : a*(i%(a+b)) ≤ (a+b)*min a (i%(a+b)) := by
    by_cases h : i%(a+b)≤a
    · rw [Nat.min_eq_right h]
      exact Nat.mul_le_mul_right _ (by omega)
    rw [Nat.min_eq_left (by omega),Nat.mul_comm (a+b)]
    by_cases e : a+b=0
    · have : a=0 := by omega
      simp [this,e]
    have := Nat.mod_lt i (show 0<a+b by omega)
    exact Nat.mul_le_mul_left _ (by omega)
  have ne := congrArg (fun v => a*v) (Nat.mod_add_div i (a+b))
  dsimp only at ne
  rw [Nat.mul_add,Nat.mul_left_comm a (a+b)] at ne
  rw [front,Nat.mul_add];omega

theorem ramp (f : Nat → Nat) (l : f 0≤x) (h : x≤f n)
    (step : ∀ i, i<n → f (i+1)≤ f i+1) :
    ∃ i≤n, f i=x := by
  induction n with
  | zero => exact ⟨0,by omega,by omega⟩
  | succ n ih =>
    by_cases g : x≤f n
    · obtain ⟨i,le,q⟩ := ih g (fun a b => step a (by omega))
      exact ⟨_,by omega,q⟩
    have := step n (by omega)
    exact ⟨n+1,by omega,by omega⟩

theorem intersection (u : 0<a+b) (v : 0<c+d)
    (lo : 0 ≤ det a b x y) (hi : 0 ≤ det x y c d) :
    ∃ i j, x = front a b i + (j-front d c j) ∧ y = (i-front a b i) + front d c j := by
  have vd : 0<d+c := by omega
  have lb : y≤front d c (x+y) := by
    apply Nat.le_of_mul_le_mul_left _ vd
    apply Nat.le_trans _ (aligned_prefix d c _)
    unfold det at hi
    rw [← Int.ofNat_mul,← Int.ofNat_mul] at hi
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_comm] at hi ⊢;omega
  have ub : x≤front a b (x+y) := by
    apply Nat.le_of_mul_le_mul_left _ u
    apply Nat.le_trans _ (aligned_prefix a b _)
    unfold det at lo
    rw [← Int.ofNat_mul,← Int.ofNat_mul] at lo
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_comm] at lo ⊢;omega
  let f := fun i => front a b i + (x+y-i-front d c (x+y-i))
  have f0 : f 0 ≤ x := by simp only [f,front_zero,Nat.sub_zero];omega
  have f1 : x≤f (x+y) := by simp [f,ub]
  have step : ∀ i, i<x+y → f (i+1) ≤ f i + 1 := by
    intro i h
    have := front_step u i
    have g := front_step vd (x+y-(i+1))
    rw [show x+y-(i+1)+1=x+y-i by omega] at g
    unfold f;omega
  obtain ⟨i,le,e⟩ := ramp f f0 f1 step
  have := front_bound u i
  have := front_bound vd (x+y-i)
  unfold f at e
  exact ⟨i,x+y-i,e.symm,by omega⟩

end ILR.Joint.Bridge
