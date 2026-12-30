import ILR.Bounds.LowerClock

namespace ILR.Joint.Bridge
open Free
variable {a b c d i j k l n m x y r s t : Nat} {A B : Row}

inductive Slot where
  | left (a b i : Nat)
  | right (c d j : Nat)
deriving DecidableEq

def red (e : Bool) : Nat := if e then 1 else 0
def blue (e : Bool) : Nat := if e then 0 else 1

@[simp] theorem shade_len (e : Bool) : red e + blue e = 1 := by cases e <;> rfl

theorem color_step (h : 0<a+b) (i : Nat) :
    front a b (i+1) = front a b i + red (decide (i%(a+b) < a)) ∧
    i+1-front a b (i+1) = (i-front a b i) + blue (decide (i%(a+b) < a)) := by
  have := front_bound h i
  have lt := Nat.mod_lt i h
  let q := i/(a+b)
  have eq : i%(a+b) + (a+b)*q = i := Nat.mod_add_div i (a+b)
  simp only [red,blue,decide_eq_true_eq]
  by_cases hi : i%(a+b)+1 < a+b
  · have div : (i+1)/(a+b) = q := by
      apply Nat.div_eq_of_lt_le
      · rw [Nat.mul_comm];omega
      · rw [Nat.succ_mul,Nat.mul_comm q];omega
    have rem : (i+1)%(a+b) = i%(a+b)+1 := by
      rw [Nat.mod_eq_sub_mul_div,div];omega
    unfold front at *
    rw [div,rem]
    unfold q;split <;> omega
  · have e : i+1=(a+b)*(q+1) := by rw [Nat.mul_succ];omega
    unfold front at *
    rw [e,Nat.mul_mod_right,Nat.mul_div_cancel_left _ h,Nat.mul_succ a]
    unfold q at *;split <;> omega

theorem mstep (t n : Nat) : (t%n+1)%n=(t+1)%n := by
  simp [Nat.mod_add_mod]

/-- Atomic pulses, before subdivision. Right slots are numbered backwards. -/
inductive Pulse (A B : Row) : Slot → Bool → Slot → Prop where
  | left {a b i} : (a,b)∈A → i<a+b →
      Pulse A B (.left a b i) (decide (i<a)) (.left a b ((i+1)%(a+b)))
  | right {c d j} : (c,d)∈B → j<d+c →
      Pulse A B (.right c d ((j+1)%(d+c))) (decide (d≤j)) (.right c d j)
  | turn {a b c d i j} : (a,b)∈A → (c,d)∈B → i<a+b → j<d+c →
      gate a b c d i j →
      Pulse A B (.left a b i) true (.right c d j)

inductive Trip (A B : Row) : Nat → Nat → Slot → Prop where
  | start {a b} : (a,b)∈A → Trip A B 0 0 (.left a b 0)
  | step {u v e i j} : Trip A B i j u → Pulse A B u e v →
      Trip A B (i+red e) (j+blue e) v

theorem left_run (h : 0<a+b) (ha : (a,b)∈A) (i : Nat) :
    Trip A B (front a b i) (i-front a b i) (.left a b (i%(a+b))) := by
  induction i with
  | zero => simpa [front_zero] using (Trip.start (B:=B) ha)
  | succ i ih =>
    have x := Trip.step ih (.left ha (Nat.mod_lt i h))
    rw [mstep] at x
    rw [(color_step h i).2,(color_step h i).1]
    exact x

theorem right_run (h : 0<d+c) (hb : (c,d)∈B) (j : Nat)
    (f : Trip A B x y (.right c d (j%(d+c)))) :
    Trip A B (x+(j-front d c j)) (y+front d c j) (.right c d 0) := by
  induction j generalizing x y with
  | zero => simpa [front_zero] using f
  | succ j ih =>
    rw [← mstep] at f
    have x := ih (Trip.step f (.right hb (Nat.mod_lt j h)))
    rw [(color_step h j).2,(color_step h j).1]
    simp only [red,blue,decide_eq_true_eq] at x ⊢
    by_cases t : j%(d+c)<d
    · simp only [if_pos t,if_neg (Nat.not_le.mpr t), Nat.add_zero, Nat.add_assoc,
        Nat.add_comm 1] at x ⊢;exact x
    simp only [if_neg t,if_pos (Nat.le_of_not_lt t), Nat.add_zero, Nat.add_assoc,
        Nat.add_comm 1] at x ⊢;exact x

end ILR.Joint.Bridge
