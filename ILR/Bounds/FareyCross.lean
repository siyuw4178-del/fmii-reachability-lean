import ILR.Bounds.FareyAdmission
/-! Exact reverse periodic extension and real crossing against
the new word. Every frequency is handled by the same construction,
including c=0, d=1. -/
namespace ILR.Joint.Previsit.Reset
open Free Spectrum
open Bridge (front front_zero front_bound aligned_prefix residual front_step color_step red blue)
open Direct (addR addL scaleR scaleL bound afford after_setup)
variable {a b c d i j k l n m x y r s t p q z h f g B Y K U V X : Nat} {H : Int}
noncomputable section


def rev (c d Y j : Nat) := pen c d (8*(c+d)/Y) (j%(c+d)) + c*(j/(c+d))
def tailB (c d Y j : Nat) := j-rev c d Y j

theorem rev_mod (j : Nat) (v : j<c+d) : rev c d Y j=pen c d (8*(c+d)/Y) j := by
  rw [rev,Nat.mod_eq_of_lt v,Nat.div_eq_of_lt v,Nat.mul_zero,Nat.add_zero]

theorem rev_res (v : 0<d) (j : Nat) :
    rev c d Y j=rev c d Y (j%(c+d))+c*(j/(c+d)) ∧
    tailB c d Y j=tailB c d Y (j%(c+d))+d*(j/(c+d)) := by
  have u : 0<c+d := by omega
  have g : rev c d Y j=rev c d Y (j%(c+d))+c*(j/(c+d)) := by
    rw [rev_mod _ (Nat.mod_lt j u)];rfl
  have e := Nat.mod_add_div j (c+d)
  rw [Nat.add_mul] at e
  have h : rev c d Y (j%(c+d))≤j%(c+d) := by
    rw [rev_mod _ (Nat.mod_lt j u)];exact pen_le _ _ _ _
  exact ⟨g,by unfold tailB;omega⟩

theorem rev_bound (_v : 0<d) (j : Nat) : rev c d Y j≤j := by
  have g := pen_le c d (8*(c+d)/Y) (j%(c+d))
  have e := Nat.mod_add_div j (c+d)
  rw [Nat.add_mul] at e
  unfold rev;omega

theorem rev_step (v : 0<d) (j : Nat) :
    rev c d Y j≤rev c d Y (j+1) ∧ rev c d Y (j+1)≤rev c d Y j+1 := by
  have u : 0<c+d := by omega
  have e := Nat.mod_add_div j (c+d)
  have h := Nat.mod_lt j u
  have p := pen_step c d (8*(c+d)/Y) (j%(c+d))
  have eq : rev c d Y (j+1)=pen c d (8*(c+d)/Y) (j%(c+d)+1)+c*(j/(c+d)) := by
    rw [show j+1=j%(c+d)+1+(c+d)*(j/(c+d)) by omega,rev,
      Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ u]
    by_cases t : j%(c+d)+1<c+d
    · rw [Nat.mod_eq_of_lt t,Nat.div_eq_of_lt t,Nat.zero_add]
    rw [show j%(c+d)+1=c+d by omega,pen_end v,Nat.mod_self, Nat.div_self u,pen_zero,Nat.mul_add,
       Nat.mul_one,Nat.zero_add]
  rw [eq,rev];omega

theorem rev_mon (v : 0<d) (le : i≤j) : rev c d Y i≤rev c d Y j := by
  induction j with
  | zero => rw [show i=0 by omega];exact Nat.le_refl _
  | succ j ih =>
    by_cases e : i=j+1
    · rw [e];exact Nat.le_refl _
    exact Nat.le_trans (ih (by omega)) (rev_step v j).1

theorem rev_shift (v : 0<d) (j t : Nat) :
    rev c d Y (j+(c+d)*t)=rev c d Y j+c*t := by
  have u : 0<c+d := by omega
  rw [rev,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ u,
    Nat.mul_add c,←Nat.add_assoc];rfl

theorem rev_high (v : 0<d) (j : Nat) :
    rev c d Y j*(c+d)< j*c+2*(c+d) := by
  have u : 0<c+d := by omega
  let B := 8*(c+d)/Y
  let i := j%(c+d)
  have il := Nat.mod_lt j u
  have h := pos_band (B:=B) u v rfl rfl (Nat.le_of_lt il)
  have z := pen_le c d B i
  change pen c d B i*d<(i-pen c d B i)*c+2*(c+d) at h
  rw [Nat.sub_mul] at h
  have w := Nat.mul_le_mul_right c z
  have r : j*c=i*c+c*(j/(c+d))*(c+d) := by
    have e := congrArg (fun k => k*c) (Nat.mod_add_div j (c+d))
    dsimp only at e
    rw [Nat.add_mul,Nat.mul_comm ((c+d)*_), Nat.mul_left_comm c, ←Nat.mul_assoc,
      Nat.mul_comm (c+d), Nat.mul_assoc c, Nat.mul_comm (c+d) (j/(c+d)),←Nat.mul_assoc] at e
    exact e.symm
  change (pen c d B i+c*(j/(c+d)))*(c+d)<_
  rw [Nat.add_mul,Nat.mul_add,r];omega

private theorem back_equal (v : 0<d) (e : (h+r)%(c+d)=j%(c+d)) (l : h≤j) :
    rev c d Y (h+r)+rev c d Y (j-h)=rev c d Y j+rev c d Y r := by
  have g := Nat.mod_add_div (h+r) (c+d)
  have f := Nat.mod_add_div j (c+d)
  rw [e] at g
  have key : r+(c+d)*(j/(c+d)) = j-h+(c+d)*((h+r)/(c+d)) := by omega
  have a := congrArg (rev c d Y) key
  rw [rev_shift (Y:=Y) (c:=c) v,rev_shift (Y:=Y) (c:=c) v] at a
  have b := (rev_res (Y:=Y) (c:=c) v (h+r)).1
  rw [e] at b
  have := (rev_res (Y:=Y) (c:=c) v j).1
  omega

/-- Independent of any other ring, this excludes pollution of every
straight left prefix by an edge to the indicated physical right slot. -/
def Safe (a b c d Y i j : Nat) : Prop := ∀ h r, (h+r)%(c+d)=j →
  front a b i + rev c d Y (h+r)<front a b (i+h+1) + rev c d Y r

theorem Safe.prefix (u : 0<a+b) (ok : Safe a b c d Y (i%(a+b)) j)
    (e : (h+r)%(c+d)=j) :
    front a b i+rev c d Y (h+r)<front a b (i+h+1)+rev c d Y r := by
  have f := ok h r e
  have g := Nat.mod_add_div i (a+b)
  rw [show i+h+1=i%(a+b)+h+1+(a+b)*(i/(a+b)) by omega,
    front_shift u,(residual u i).1]
  omega

theorem finite_guard (u : 0<a+b) (v : 0<d) (freq : 0<det a b c d)
    (localOk : ∀ h<(a+b)*(c+d), ∀ r, (h+r)%(c+d)=j →
      front a b i + rev c d Y (h+r)<front a b (i+h+1)+rev c d Y r) :
    Safe a b c d Y i j := by
  intro h r e
  let T := (a+b)*(c+d)
  have hp : 0<T := Nat.mul_pos u (show 0<c+d by omega)
  have f := Nat.mod_add_div h T
  let q := h/T
  let s := h%T
  have h1 : h=s+(a+b)*((c+d)*q) := by
    rw [←Nat.mul_assoc];exact f.symm
  have h2 : h=s+(c+d)*((a+b)*q) := by
    rw [←Nat.mul_assoc,Nat.mul_comm (c+d)];exact f.symm
  rw [show h+r=s+r+(c+d)*((a+b)*q) by omega,Nat.add_mul_mod_self_left] at e
  have l := localOk s (Nat.mod_lt h hp) r e
  have drift : c*((a+b)*q)≤a*((c+d)*q) := by
    rw [←Nat.mul_assoc,←Nat.mul_assoc]
    apply Nat.mul_le_mul_right
    rw [det,←Int.ofNat_mul,←Int.ofNat_mul] at freq
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_comm c a,Nat.mul_comm c b]
    omega
  rw [show h+r=s+r+(c+d)*((a+b)*q) by omega,
      show i+h+1=i+s+1+(a+b)*((c+d)*q) by omega,rev_shift (Y:=Y) (c:=c) v,front_shift u]
  omega


/-- Fix total length and retain the *last* crossing.  Existence of
an arbitrary equal colour count would not imply the final clause. -/
theorem intersection (u : 0<a+b) (v : 0<d) (freq : 0<det a b c d)
    (lo : (↑(a*((a+b)*(c+d))):Int)<det a b x y) (hi : 2*(↑(c+d):Int)≤det x y c d) :
    ∃ i j, x=front a b i + rev c d Y j ∧ y=i-front a b i + tailB c d Y j ∧
      (a+b)*(c+d)<j ∧ Safe a b c d Y (i%(a+b)) (j%(c+d)) := by
  let T := x+y
  let f := fun i => front a b i + rev c d Y (T-i)
  have start : f 0 ≤ x := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<c+d by omega)
    simp only [f,T,front_zero,Nat.zero_add,Nat.sub_zero]
    have := rev_high (c:=c) (Y:=Y) v (x+y)
    rw [det,←Int.ofNat_mul,←Int.ofNat_mul] at hi
    rw [Nat.add_mul] at this
    rw [Nat.mul_add x];omega
  obtain ⟨i,le,leq,above⟩ := last_le f T start
  let j := T-i
  have eq : i+j=x+y := by unfold j T;omega
  have many : (a+b)*(c+d)<j := by
    by_cases h : (a+b)*(c+d)<j
    · exact h
    have a1 := aligned_prefix a b i
    have a2 := Nat.mul_le_mul_left a (Nat.le_of_not_lt h)
    have a3 := Nat.mul_le_mul_left (a+b) (show front a b i≤x by unfold f at leq;omega)
    have a4 := congrArg (fun t => a*t) eq
    dsimp only at a4
    rw [Nat.mul_add,Nat.mul_add] at a4
    rw [Nat.add_mul a b x] at a3
    rw [det,←Int.ofNat_mul,←Int.ofNat_mul] at lo
    omega
  have g := above (i+1) (by omega) (by unfold T;omega)
  have g' := rev_mon (Y:=Y) (c:=c) v (show T-(i+1)≤T-i by omega)
  have h := front_step u i
  have hit : front a b i + rev c d Y j = x := by unfold f at leq g;unfold j;omega
  have h0 : front a b i < front a b (i+1) := by unfold f at leq g;omega
  have b0 := front_bound u i
  have c0 := rev_bound (Y:=Y) (c:=c) v j
  refine ⟨i,j,hit.symm,by unfold tailB;omega,many,finite_guard (Y:=Y) u v freq ?_⟩
  intro s hs r e
  have z : front a b i+rev c d Y (s+r)<front a b (i+s+1)+rev c d Y r := by
    by_cases hzero : s=0
    · subst s;simp [h0]
    have a1 := above (i+s) (by omega) (by unfold T;omega)
    have a2 := (front_step u (i+s)).1
    have a3 := back_equal (Y:=Y) (c:=c) v e (by omega : s≤j)
    unfold f at a1
    rw [show T-(i+s)=j-s by unfold j;omega] at a1
    omega
  have f' := Nat.mod_add_div i (a+b)
  rw [show i+s+1=i%(a+b)+s+1+(a+b)*(i/(a+b)) by omega,
      front_shift u,(residual u i).1] at z
  omega

def projection (c d Y j : Nat) := det (rev c d Y j) (tailB c d Y j) c d
def cross (a b c d Y i j : Nat) :=
  det (front a b i+rev c d Y j) (i-front a b i+1+tailB c d Y j) c d
theorem residual_cross (u : 0<a+b) (v : 0<d) (i j : Nat) :
    cross a b c d Y i j =
    cross a b c d Y (i%(a+b)) (j%(c+d)) + det a b c d*(↑(i/(a+b)):Int) := by
  obtain ⟨hr,hb⟩ := residual u i
  obtain ⟨hl,hg⟩ := rev_res (Y:=Y) (c:=c) v j
  have e : det c d c d=0 := by simp [det,Int.mul_comm]
  unfold cross
  rw [show front a b i+rev c d Y j =
    (front a b (i%(a+b))+rev c d Y (j%(c+d)))+a*(i/(a+b))+c*(j/(c+d)) by omega,
    show i-front a b i+1+tailB c d Y j =
    (i%(a+b)-front a b (i%(a+b))+1+tailB c d Y (j%(c+d)))+b*(i/(a+b))+d*(j/(c+d)) by omega,
    addL,addL,scaleL,scaleL,e,Int.zero_mul,Int.add_zero]


theorem small_suffix (h : r<c+d) :
    rev c d Y r≤c ∧ tailB c d Y r≤d := by
  by_cases u : d=0
  · subst d
    simp only [Nat.add_zero] at h
    have g : pen c 0 (8*(c+0)/Y) r=r := by
      have w := (drawn c 0 (8*(c+0)/Y) r).1
      have z := pen_le c 0 (8*(c+0)/Y) r;omega
    unfold tailB;rw [rev_mod _ (by omega),g];omega
  unfold tailB
  rw [rev_mod _ h]
  exact ⟨pen_cap (by omega) (Nat.le_of_lt h),by have := (drawn c d (8*(c+d)/Y) r).1;omega⟩
end
end ILR.Joint.Previsit.Reset
