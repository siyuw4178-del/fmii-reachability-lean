import ILR.Bounds.Prefix

namespace ILR.Joint.Bridge
variable {a b c d i j k l n m x y r s : Nat}

theorem residual (h : 0<a+b) (i : Nat) :
    front a b i = front a b (i%(a+b))+a*(i/(a+b)) ∧
    i-front a b i = (i%(a+b)-front a b (i%(a+b))) + b*(i/(a+b)) := by
  have le := Nat.mod_lt i h
  have e : front a b (i%(a+b)) = min a (i%(a+b)) := by
    simp [front,Nat.div_eq_of_lt le,Nat.mod_eq_of_lt le]
  have t := Nat.mod_add_div i (a+b)
  rw [Nat.add_mul] at t
  rw [e];unfold front;omega

def congruent (a b c d x y : Nat) :=
  det a b c d ∣ det x y c d ∧ det a b c d ∣ det a b x y

private theorem cancel {D F R : Int} (k : Nat) (e : F-R=D*k) : D ∣ F ↔ D ∣ R := by
  have : D ∣ F-R := ⟨_,e⟩
  constructor
  · intro f
    have z := Int.dvd_sub f this
    rwa [show F-(F-R)=R by omega] at z
  · intro r
    have z := Int.dvd_add this r
    rwa [show F-R+R=F by omega] at z

theorem cut_loops (hx : x=r+a*k+c*l) (hy : y=s+b*k+d*l) :
    congruent a b c d x y ↔ congruent a b c d r s := by
  obtain ⟨p,q⟩ := cramer_mul a b c d r s k l
  rw [← hx,← hy] at p q
  unfold congruent
  apply and_congr
  · apply cancel k
    simp only [first,form,det,Int.mul_neg,Int.neg_mul,Int.mul_comm] at p ⊢;omega
  · apply cancel l
    simp only [second,form,det,Int.mul_neg,Int.neg_mul,Int.mul_comm] at q ⊢;omega

/-- The gate is present iff the two slot residues avoid the zero class. -/
def gate (a b c d i j : Nat) :=
  ¬congruent a b c d (front a b i + (j-front d c j)) (i-front a b i + front d c j)

def competes (a b c d x y : Nat) :=
  ∃ i j, x=front a b i + (j-front d c j) ∧ y=i-front a b i+front d c j ∧
    gate a b c d (i%(a+b)) (j%(d+c))

theorem gate_test (u : 0<a+b) (v : 0<c+d)
    (hx : x=front a b i+(j-front d c j)) (hy : y=i-front a b i+front d c j) :
    gate a b c d (i%(a+b)) (j%(d+c)) ↔ ¬congruent a b c d x y := by
  have := residual u i
  have := residual (a:=d) (b:=c) (by omega) j
  exact not_congr (cut_loops (k:=i/(a+b)) (l:=j/(d+c)) (by omega) (by omega)).symm

theorem lower_gate (u : 0<a+b) (v : 0<c+d)
    (lo : 0≤det a b x y) (hi : 0≤det x y c d) :
    competes a b c d x y ↔ ¬congruent a b c d x y := by
  constructor
  · rintro ⟨_,_,hx,hy,g⟩
    exact (gate_test u v hx hy).mp g
  · intro e
    obtain ⟨i,j,hx,hy⟩ := intersection u v lo hi
    exact ⟨i,j,hx,hy,(gate_test u v hx hy).mpr e⟩

end ILR.Joint.Bridge
