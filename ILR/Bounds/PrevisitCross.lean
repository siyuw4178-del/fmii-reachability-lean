import ILR.Bounds.TailDyad

/-!
# Blue transfer chosen at the last upward crossing

A path that leaves a left periodic word must never hit the red count of
a straight prefix of that same word, even if it stops in the middle of a
right period.  A last crossing, unlike an arbitrary intersection, gives
this strict inequality.  All path lengths here exclude the input edge.
-/
namespace ILR.Joint.Previsit
open Free Spectrum
open Bridge (front front_zero front_bound aligned_prefix residual front_step)
open Direct (addR addL scaleR scaleL bound afford after_setup)
variable {a b c d i j k l n m x y r s t p q z h : Nat}

def rev (c d j : Nat) := j*c/(c+d)
def tailB (c d j : Nat) := j-rev c d j

theorem rev_low (c d j : Nat) : rev c d j*(c+d) ≤ j*c :=
  Nat.div_mul_le_self _ _

theorem rev_bound (v : 0<c+d) (j : Nat) : rev c d j≤j := by
  have g := rev_low c d j
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans g (Nat.mul_le_mul_left j (by omega))) v

theorem rev_mon (v : 0<c+d) {i j : Nat} (le : i≤j) :
    rev c d i≤rev c d j :=
  (Nat.le_div_iff_mul_le v).mpr (Nat.le_trans (rev_low _ _ _) (Nat.mul_le_mul_right _ le))

theorem rev_step (v : 0<c+d) (j : Nat) :
    rev c d j≤rev c d (j+1) ∧ rev c d (j+1)≤rev c d j+1 := by
  refine ⟨rev_mon v (by omega),?_⟩
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul v).mpr
  have e := Nat.mod_add_div (j*c) (c+d)
  have f := Nat.mod_lt (j*c) v
  rw [Nat.succ_mul,Nat.succ_mul,Nat.succ_mul]
  rw [Nat.mul_comm (c+d)] at e
  unfold rev at *
  omega

theorem rev_shift (v : 0<c+d) (j t : Nat) :
    rev c d (j+(c+d)*t)=rev c d j+c*t := by
  unfold rev
  rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_comm t c,Nat.add_mul_div_left _ _ v]

theorem front_shift (u : 0<a+b) (i t : Nat) :
    front a b (i+(a+b)*t)=front a b i+a*t := by
  rw [(residual u _).1,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ u,
    Nat.mul_add,←Nat.add_assoc,←(residual u i).1]

theorem rev_res (v : 0<c+d) (j : Nat) :
    rev c d j=rev c d (j%(c+d))+c*(j/(c+d)) ∧
    tailB c d j=tailB c d (j%(c+d))+d*(j/(c+d)) := by
  have g := rev_shift v (j%(c+d)) (j/(c+d))
  rw [Nat.mod_add_div] at g
  have e := Nat.mod_add_div j (c+d)
  rw [Nat.add_mul] at e
  have := rev_bound v (j%(c+d))
  exact ⟨g,by unfold tailB;omega⟩

private theorem back_equal (v : 0<c+d) (e : (h+r)%(c+d)=j%(c+d)) (l : h≤j) :
    rev c d (h+r)+rev c d (j-h)=rev c d j+rev c d r := by
  have g := Nat.mod_add_div (h+r) (c+d)
  have f := Nat.mod_add_div j (c+d)
  rw [e] at g
  have key : r+(c+d)*(j/(c+d)) = j-h+(c+d)*((h+r)/(c+d)) := by omega
  have a := congrArg (rev c d) key
  rw [rev_shift v,rev_shift v] at a
  have b := (rev_res v (h+r)).1
  rw [e] at b
  have := (rev_res v j).1
  omega

theorem last_le (f : Nat → Nat) (T : Nat) (h : f 0≤x) :
    ∃ i≤T, f i≤x ∧ ∀ k, i<k → k≤T → x<f k := by
  induction T with
  | zero => exact ⟨0,Nat.le_refl _,h,fun _ e g => by omega⟩
  | succ T ih =>
    by_cases ok : f (T+1)≤x
    · exact ⟨T+1,Nat.le_refl _,ok,fun _ e g => by omega⟩
    obtain ⟨i,l,q,r⟩ := ih
    refine ⟨i,by omega,q,?_⟩
    intro k b c
    by_cases d : k=T+1
    · rw [d];omega
    exact r k b (by omega)

/-- Independent of any other ring, this excludes pollution of every
straight left prefix by an edge to the indicated physical right slot. -/
def Safe (a b c d i j : Nat) : Prop := ∀ h r, (h+r)%(c+d)=j →
  front a b i + rev c d (h+r)<front a b (i+h+1) + rev c d r

theorem Safe.prefix (u : 0<a+b) (ok : Safe a b c d (i%(a+b)) j)
    (e : (h+r)%(c+d)=j) :
    front a b i+rev c d (h+r)<front a b (i+h+1)+rev c d r := by
  have f := ok h r e
  have g := Nat.mod_add_div i (a+b)
  rw [show i+h+1=i%(a+b)+h+1+(a+b)*(i/(a+b)) by omega,
    front_shift u,(residual u i).1]
  omega

theorem finite_guard (u : 0<a+b) (v : 0<c+d) (freq : 0<det a b c d)
    (localOk : ∀ h<(a+b)*(c+d), ∀ r, (h+r)%(c+d)=j →
      front a b i + rev c d (h+r)<front a b (i+h+1)+rev c d r) :
    Safe a b c d i j := by
  intro h r e
  let T := (a+b)*(c+d)
  have hp : 0<T := Nat.mul_pos u v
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
      show i+h+1=i+s+1+(a+b)*((c+d)*q) by omega,rev_shift v,front_shift u]
  omega


/-- Fix total length and retain the *last* crossing.  Existence of
an arbitrary equal colour count would not imply the final clause. -/
theorem intersection (u : 0<a+b) (v : 0<c+d) (freq : 0<det a b c d)
    (lo : (↑(a*((a+b)*(c+d))):Int)<det a b x y) (hi : 0≤det x y c d) :
    ∃ i j, x=front a b i + rev c d j ∧ y=i-front a b i + tailB c d j ∧
      (a+b)*(c+d)<j ∧ Safe a b c d (i%(a+b)) (j%(c+d)) := by
  let T := x+y
  let f := fun i => front a b i + rev c d (T-i)
  have start : f 0 ≤ x := by
    apply Nat.le_of_mul_le_mul_right _ v
    simp only [f,T,front_zero,Nat.zero_add,Nat.sub_zero]
    apply Nat.le_trans (rev_low _ _ _)
    rw [det,←Int.ofNat_mul,←Int.ofNat_mul] at hi
    rw [Nat.add_mul,Nat.mul_add];omega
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
  have g' := rev_mon v (show T-(i+1)≤T-i by omega)
  have h := front_step u i
  have hit : front a b i + rev c d j = x := by unfold f at leq g;unfold j;omega
  have h0 : front a b i < front a b (i+1) := by unfold f at leq g;omega
  have b0 := front_bound u i
  have c0 := rev_bound v j
  refine ⟨i,j,hit.symm,by unfold tailB;omega,many,finite_guard u v freq ?_⟩
  intro s hs r e
  have z : front a b i+rev c d (s+r)<front a b (i+s+1)+rev c d r := by
    by_cases hzero : s=0
    · subst s;simp [h0]
    have a1 := above (i+s) (by omega) (by unfold T;omega)
    have a2 := (front_step u (i+s)).1
    have a3 := back_equal v e (by omega : s≤j)
    unfold f at a1
    rw [show T-(i+s)=j-s by unfold j;omega] at a1
    omega
  have f' := Nat.mod_add_div i (a+b)
  rw [show i+s+1=i%(a+b)+s+1+(a+b)*(i/(a+b)) by omega,
      front_shift u,(residual u i).1] at z
  omega

theorem budget_gap (u : 0<a+b) (v : 0<c+d) (total : a+b+c+d≤n)
    (cost : n*n*n≤t) : a*((a+b)*(c+d))+n*n<t := by
  have n0 : 0<n := by omega
  have a1 := Nat.mul_lt_mul_of_pos_right (show a+b<n by omega) v
  have a2 := Nat.mul_le_mul_left n (show c+d≤n by omega)
  have a3 := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_lt_of_le a1 a2) u
  have a4 := Nat.mul_le_mul_right (n*n) (show a+b+1≤n by omega)
  have a5 := Nat.mul_le_mul_right ((a+b)*(c+d)) (show a≤a+b by omega)
  rw [Nat.succ_mul,Nat.mul_comm n (n*n)] at a4
  omega

def projection (c d j : Nat) := det (rev c d j) (tailB c d j) c d
def cross (a b c d i j : Nat) :=
  det (front a b i+rev c d j) (i-front a b i+1+tailB c d j) c d
def Guard (a b c d p i j : Nat) :=
  ∀ r<c+d, ¬ (p:Int) ∣ cross a b c d i j-projection c d r

theorem residual_cross (u : 0<a+b) (v : 0<c+d) (i j : Nat) :
    cross a b c d i j =
    cross a b c d (i%(a+b)) (j%(c+d)) + det a b c d*(↑(i/(a+b)):Int) := by
  obtain ⟨hr,hb⟩ := residual u i
  obtain ⟨hl,hg⟩ := rev_res v j
  have e : det c d c d=0 := by simp [det,Int.mul_comm]
  unfold cross
  rw [show front a b i+rev c d j =
    (front a b (i%(a+b))+rev c d (j%(c+d)))+a*(i/(a+b))+c*(j/(c+d)) by omega,
    show i-front a b i+1+tailB c d j =
    (i%(a+b)-front a b (i%(a+b))+1+tailB c d (j%(c+d)))+b*(i/(a+b))+d*(j/(c+d)) by omega,
    addL,addL,scaleL,scaleL,e,Int.zero_mul,Int.add_zero]

theorem small_suffix (h : r<c+d) :
    rev c d r≤c ∧ tailB c d r≤d := by
  have v : 0<c+d := by omega
  have a1 := rev_mon v (Nat.le_of_lt h)
  have e : rev c d (c+d)=c := by
    unfold rev
    exact Nat.mul_div_cancel_left _ v
  have a2 : r≤rev c d r+d := by
    by_cases h' : r≤d
    · omega
    have f : r-d≤rev c d r := by
      apply (Nat.le_div_iff_mul_le v).mpr
      have := Nat.mul_le_mul_right d (show r-d≤c by omega)
      have := Nat.mul_le_mul_right c (show d≤r by omega)
      rw [Nat.mul_add,Nat.sub_mul r d c,Nat.mul_comm d c] at *
      omega
    omega
  exact ⟨by omega,by unfold tailB;omega⟩

end ILR.Joint.Previsit
