import ILR.Bounds.VolumeLoss

namespace ILR.Joint.Volume
open Free Spectrum
variable {a b c d i j k l n m x y r s t p q Y : Nat} {A B : Row} {L S : List Nat}

def primeTest (p : Nat) : Bool :=
  decide (1<p) && (List.range p).all (fun k => decide (¬k∣p ∨ k=1))

theorem test_iff : primeTest p ↔ Prime p := by
  simp only [primeTest,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range]
  constructor
  · rintro ⟨h,g⟩
    refine ⟨h,?_⟩
    intro k e
    by_cases l : k=p
    · exact .inr l
    have := Nat.le_of_dvd (by omega) e
    exact .inl ((g k (by omega)).resolve_left (fun ne => ne e))
  rintro ⟨h,g⟩
  refine ⟨h,?_⟩
  intro k e
  by_cases d : k∣p
  · exact .inr ((g k d).resolve_right (by omega))
  exact .inl d

def smallPrimes (n q : Nat) : List Nat :=
  (List.range q).filter (fun p => decide (n<p) && primeTest p)

theorem Clean.prime_sum (h : Clean n Y A B L) (q : Nat) :
    q*L.length ≤ L.sum + deficit q (smallPrimes n q) := by
  apply sum_deficit h.distinct
  intro p f u
  obtain ⟨g,s,_⟩ := h.contain _ f
  exact List.mem_filter.mpr ⟨List.mem_range.mpr u,by simp [g,test_iff.mpr s]⟩

/-- Volume obstruction with an independently chosen prime cutoff q.
    No need to assume the high-determinant cells themselves are all primes. -/
theorem volume_upper (q t : Nat) (h : (t-1)*(t-1)<4*r)
    (bad : (n-t)*(n-t)+4*deficit q (smallPrimes n q) < 4*(q*r+r)) :
    count n Y < r := by
  apply Nat.lt_of_not_ge
  intro g
  obtain ⟨A,B,L,d,e⟩ := clean_at g
  rw [←e] at h bad
  have := d.volume h
  have := d.prime_sum q
  omega

/-- A list witness uses only Boolean checks on bounded natural numbers. -/
def Pass (n Y : Nat) (A B : Row) (p : Nat) :=
  (decide (n<p) && primeTest p) &&
    (allDets A B).any (fun i => decide (i≤Y ∧ p∣i))

theorem lower_list (x y : Nat) (A B : Row) (L : List Nat)
    (h : mass A + mass B≤n) (s : Side x y A B)
    (z : L.Nodup) (f : L.all (Pass n Y A B)) :
    L.length ≤ count n Y := by
  apply Nat.le_trans _ ((count_spec n Y).1 _ _ _ _ h s)
  apply len_sub z
  intro p e
  have g := List.all_eq_true.mp f p e
  simp only [Pass,Bool.and_eq_true,decide_eq_true_eq,test_iff,List.any_eq_true] at g
  obtain ⟨⟨a,b⟩,d,m,t,u⟩ := g
  exact record ⟨a,b,d,m,t,u⟩ (det_positive s)

end ILR.Joint.Volume
