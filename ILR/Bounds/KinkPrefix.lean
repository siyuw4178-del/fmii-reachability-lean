import ILR.Bounds.KinkPacking

namespace ILR.Joint.Kink
open Free Spectrum
open Bridge (Slot red blue shade_len mstep lcmList list_spec list_pos slots slots_len
  front front_zero front_bound aligned_prefix residual color_step ramp front_step)
open Direct (addR addL scaleR scaleL bound afford after_setup)
variable {a b c d i j k l n m x y r s t p q z g Z Y h : Nat} {A B : Row} {K : Int}

/-- Right word read backwards: B^(d-1) R B R^(c-1). -/
def bent (d c j : Nat) := front d c j - if j%(d+c)=d then 1 else 0

def edge (d r : Nat) : Bool := decide (r+1=d ∨ d<r)

theorem bent_zero (d c : Nat) : bent d c 0=0 := by simp [bent,front_zero]

theorem bent_bound (v : 0<d+c) (j : Nat) : bent d c j≤j :=
  Nat.le_trans (Nat.sub_le _ _) (front_bound v j)

theorem bent_turn (d0 : 0<d) (c0 : 0<c) (j : Nat) :
    j+1-bent d c (j+1) = (j-bent d c j)+red (edge d (j%(d+c))) ∧
    bent d c (j+1) = bent d c j+blue (edge d (j%(d+c))) := by
  have v : 0<d+c := by omega
  have f := color_step v j
  have h := front_bound v j
  have r := Nat.mod_lt j v
  have t : (j+1)%(d+c)=d ↔ j%(d+c)+1=d := by
    rw [←mstep]
    by_cases l : j%(d+c)+1<d+c
    · rw [Nat.mod_eq_of_lt l]
    rw [show j%(d+c)+1=d+c by omega,Nat.mod_self];omega
  have ht : j%(d+c) = d → 0<front d c j := by
    intro h
    rw [front,h,Nat.min_self]
    omega
  simp only [bent,edge,red,blue,decide_eq_true_eq,t] at f ⊢
  split at f <;> split <;> split <;> split <;> omega

theorem bent_step (d0 : 0<d) (c0 : 0<c) (j : Nat) :
    bent d c j ≤ bent d c (j+1) ∧ bent d c (j+1)≤bent d c j+1 := by
  rw [(bent_turn d0 c0 j).2]
  unfold blue
  split <;> omega

theorem bent_res (d0 : 0<d) (c0 : 0<c) (i : Nat) :
    bent d c i = bent d c (i%(d+c))+d*(i/(d+c)) ∧
    i-bent d c i = (i%(d+c)-bent d c (i%(d+c))) + c*(i/(d+c)) := by
  have v : 0<d+c := by omega
  have f := residual v i
  have g := front_bound v (i%(d+c))
  have e : i%(d+c) = d → 0<front d c (i%(d+c)) := by
    intro u
    have y := Nat.mod_lt i v
    simp [front,Nat.div_eq_of_lt y,Nat.mod_eq_of_lt y,u,d0, Nat.mod_eq_of_lt
      (show d<d+c by omega)]
    omega
  simp only [bent,Nat.mod_mod]
  have f' := front_bound v i
  split <;> omega

theorem bent_end (d0 : 0<d) (c0 : 0<c) (hi : 0≤det x y c d) :
    y≤bent d c (x+y) := by
  have v : 0<d+c := by omega
  have u : (d+c)*y≤d*(x+y) := by
    rw [det,←Int.ofNat_mul,←Int.ofNat_mul] at hi
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_comm] at hi ⊢;omega
  unfold bent
  split
  · rename_i h
    have e : d*(x+y)<(d+c)*front d c (x+y) := by
      have f := congrArg (fun z => d*z) (Nat.mod_add_div (x+y) (d+c))
      dsimp only at f
      rw [h,Nat.mul_add,Nat.mul_left_comm d (d+c)] at f
      rw [front,h,Nat.min_self,Nat.mul_add (d+c)]
      have z := Nat.mul_lt_mul_of_pos_right (show d<d+c by omega) d0
      omega
    have := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt u e)
    omega
  rw [Nat.sub_zero]
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans u (aligned_prefix _ _ _)) v

theorem intersection (u : 0<a+b) (d0 : 0<d) (c0 : 0<c)
    (lo : 0 ≤ det a b x y) (hi : 0 ≤ det x y c d) :
    ∃ i j, x = front a b i + (j-bent d c j) ∧ y = (i-front a b i) + bent d c j := by
  have vd : 0<d+c := by omega
  have lb := bent_end d0 c0 hi
  have ub : x≤front a b (x+y) := by
    apply Nat.le_of_mul_le_mul_left _ u
    apply Nat.le_trans _ (aligned_prefix a b _)
    unfold det at lo
    rw [← Int.ofNat_mul,← Int.ofNat_mul] at lo
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_comm] at lo ⊢;omega
  let f := fun i => front a b i + (x+y-i-bent d c (x+y-i))
  have f0 : f 0 ≤ x := by simp only [f,front_zero,Nat.sub_zero];omega
  have f1 : x≤f (x+y) := by simp [f,ub]
  have step : ∀ i, i<x+y → f (i+1) ≤ f i + 1 := by
    intro i h
    have := front_step u i
    have g := bent_step d0 c0 (x+y-(i+1))
    rw [show x+y-(i+1)+1=x+y-i by omega] at g
    unfold f;omega
  obtain ⟨i,le,e⟩ := ramp f f0 f1 step
  have := front_bound u i
  have := bent_bound vd (x+y-i)
  unfold f at e
  exact ⟨i,x+y-i,e.symm,by omega⟩

end ILR.Joint.Kink
