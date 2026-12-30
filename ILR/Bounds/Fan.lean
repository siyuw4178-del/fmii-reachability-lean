import Std

/-! Elementary planar compression using mediants. No real polytope
    library, convexity oracle or unproved integer-programming lemma.
    A unimodular pair of nonnegative columns p=(a,b), q=(c,d) is
    refined until a+c or b+d in the *coordinatewise sum p+q*
    would exceed the coefficient bound. -/
namespace ILR.Joint
variable {n C a b c d x y i j p q P : Nat} {α β X Y : Int}

/-- Coordinates and entries of the basis are bounded by n. -/
structure Sector (n a b c d : Nat) : Prop where
  det : a*d = b*c+1
  ax : a ≤ n
  ay : b ≤ n
  bx : c ≤ n
  by' : d ≤ n

/-- Stop when the mediant is outside the box. -/
def Fan (n a b c d : Nat) := Sector n a b c d ∧ (n < a+c ∨ n < b+d)

private theorem refine_pair (fuel : Nat) (s : Sector n a b c d)
    (h : 4*n < a+b+c+d+fuel) (i j : Nat) :
    ∃ A B C D I J, Fan n A B C D ∧
      a*i+c*j = A*I+C*J ∧ b*i+d*j = B*I+D*J := by
  induction fuel generalizing a b c d i j with
  | zero =>
    obtain ⟨_,_,_,_,_⟩ := s
    omega
  | succ f ih =>
    by_cases out : n < a+c ∨ n < b+d
    · exact ⟨_,_,_,_,i,j,⟨s,out⟩,rfl,rfl⟩
    obtain ⟨det,ha,hb,hc,hd⟩ := s
    have pos : 0<a ∧ 0<d := by
      have left : a ≠ 0 := fun e => by rw [e,Nat.zero_mul] at det; omega
      have right : d ≠ 0 := fun e => by rw [e,Nat.mul_zero] at det; omega
      omega
    rcases Nat.le_total i j with lt | gt
    · have t : Sector n (a+c) (b+d) c d :=
        ⟨by rw [Nat.add_mul,Nat.add_mul,Nat.mul_comm d c]; omega,by omega,by omega,hc,hd⟩
      obtain ⟨A,B,C,D,I,J,ok,r,l⟩ := ih t (by omega) i (j-i)
      rw [Nat.add_mul,Nat.add_assoc,← Nat.mul_add,Nat.add_sub_of_le lt] at r l
      exact ⟨A,B,C,D,I,J,ok,r,l⟩
    · have t : Sector n a b (a+c) (b+d) :=
        ⟨by rw [Nat.mul_add,Nat.mul_add,Nat.mul_comm b a]; omega,ha,hb,by omega,by omega⟩
      obtain ⟨A,B,C,D,I,J,ok,r,l⟩ := ih t (by omega) (i-j) j
      rw [Nat.add_mul,← Nat.add_assoc,← Nat.mul_add,Nat.sub_add_cancel gt] at r l
      exact ⟨A,B,C,D,I,J,ok,r,l⟩

theorem fan (hn : 0<n) (x y : Nat) :
    ∃ a b c d i j, Fan n a b c d ∧ x = a*i+c*j ∧ y = b*i+d*j := by
  have first : Sector n 1 0 0 1 := ⟨rfl,hn,Nat.zero_le _,Nat.zero_le _,hn⟩
  simpa using refine_pair (4*n) first (by omega) x y

def form (α β : Int) (x y : Nat) : Int := α*x+β*y

theorem inverse (s : Sector n a b c d) (α β : Int) :
    form α β a b * d - form α β c d * b = α ∧
    form α β c d * a - form α β a b * c = β := by
  have e : (a:Int)*d = (b:Int)*c+1 := by
    rw [← Int.ofNat_mul,← Int.ofNat_mul,s.det,Int.ofNat_add]; rfl
  unfold form
  constructor
  · rw [Int.add_mul,Int.add_mul,Int.mul_assoc,Int.mul_assoc,Int.mul_assoc,
      Int.mul_assoc,e,Int.mul_comm (c:Int) b,Int.mul_comm (d:Int) b,Int.mul_add,Int.mul_one]
    omega
  · rw [Int.add_mul,Int.add_mul,Int.mul_assoc,Int.mul_assoc,Int.mul_assoc,
      Int.mul_assoc,Int.mul_comm (d:Int) a,e,Int.mul_comm (c:Int) a,Int.mul_add,Int.mul_one]
    omega

private theorem sign_consistent (s : Fan n a b c d)
    (ha : α ≤ n) (hb : -(n:Int) ≤ β)
    (a1 : 0 < form α β a b) (a2 : form α β c d < 0) : False := by
  have t : ∀ k : Nat, (k:Int) ≤ form α β a b * k ∧ form α β c d * k ≤ -(k:Int) := by
    intro k
    have p := Int.mul_le_mul_of_nonneg_right (show 1 ≤ form α β a b by omega)
      (show 0 ≤ (k:Int) by omega)
    have q := Int.mul_le_mul_of_nonneg_right (show form α β c d ≤ -1 by omega)
      (show 0 ≤ (k:Int) by omega)
    rw [Int.one_mul] at p
    rw [Int.neg_mul,Int.one_mul] at q
    exact ⟨p,q⟩
  obtain ⟨l,r⟩ := inverse s.1 α β
  have := s.2
  have := (t d).1; have := (t b).2; have := (t c).1; have := (t a).2
  omega

theorem consistent (s : Fan n a b c d)
    (ha : -(n:Int) ≤ α ∧ α ≤ n) (hb : -(n:Int) ≤ β ∧ β ≤ n) :
    (0 ≤ form α β a b ∧ 0 ≤ form α β c d) ∨
    (form α β a b ≤ 0 ∧ form α β c d ≤ 0) := by
  have neg : ∀ x y, form (-α) (-β) x y = -form α β x y := by
    intro x y; unfold form; rw [Int.neg_mul,Int.neg_mul]; omega
  have up := sign_consistent s ha.2 hb.1
  have low := sign_consistent s (show -α ≤ n by omega) (show -(n:Int) ≤ -β by omega)
  rw [neg,neg] at low
  by_cases p : 0 < form α β a b ∧ form α β c d < 0
  · exact (up p.1 p.2).elim
  by_cases q : 0 < form α β c d ∧ form α β a b < 0
  · exact (low (by omega) (by omega)).elim
  omega

end ILR.Joint
