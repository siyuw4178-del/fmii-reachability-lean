import ILR.Bounds.PrevisitMask

namespace ILR.Joint.Previsit
open Free Spectrum
open Bridge (Slot red blue shade_len mstep lcmList list_spec list_pos slots slots_len
  front front_zero front_bound aligned_prefix residual color_step front_step)
open Direct (addR addL scaleR scaleL)
variable {a b c d i j k l n m x y r s t p q z h : Nat} {A B : Row} {L : List Nat}

namespace Rig
variable {F : Rig}
/-- One extra red edge to the terminal, precisely at an uncovered lap. -/
theorem exit (z : q∈F.gates) (e : (k+1)%F.M=0) (miss : ((k+1)/F.M)%q≠0) :
    F.clock q k+1=F.clock 1 (k+1) := by
  have s := (color_step F.Mpos k).1
  change F.R (k+1)=F.R k+red (decide (k%F.M<F.x)) at s
  have h := F.strong _ z
  have hy := F.gap
  rcases F.phase_next k with ⟨a,b,c⟩|⟨a,b,c⟩
  · omega
  have t : F.x<k%F.M := by unfold M at *;omega
  rw [a,←mstep] at miss
  have no : (k/F.M)%q+1≠q := fun h => miss (by rw [h,Nat.mod_self])
  rw [hand,clock,s,offset]
  simp only [gain,if_neg no,if_neg (show q≠1 by omega),if_pos t,ite_self,
      red,decide_eq_true_eq,if_neg (show ¬k%F.M<F.x by omega)]
  omega

theorem possible (g : q∈F.gates) (t h : Nat) :
    ∃ i<q, F.gain q i t ≠ h := by
  have large := F.strong _ g
  by_cases a : h=1
  · by_cases z : F.x<t
    · refine ⟨q-1,by omega,?_⟩
      simp [gain,show q-1+1=q by omega, show q≠1 by omega,show q-1≠0 by omega,show t≠0 by omega,a]
    refine ⟨0,by omega,?_⟩
    simp [gain,show q≠1 by omega,a,z]
  refine ⟨1,by omega,?_⟩
  simp [gain,show q≠1 by omega,show 2≠q by omega,Ne.symm a]

theorem policies (_g : q∈F.slotsQ) (i0 : i<q) (t : Nat) :
    ∃ A : Nat → Nat, (q≠1 → A q%q=i) ∧
      ∀ j∈F.slotsQ, j≠q → F.gain j (A j%j) t≠F.gain q i t := by
  classical
  have poss (j : Nat) : ∃ a : Nat, (j∈F.gates → j≠q → F.gain j (a%j) t≠F.gain q i t) := by
    by_cases z : j∈F.gates
    · obtain ⟨r,l,h⟩ := possible z t (F.gain q i t)
      exact ⟨r,fun _ _ => by rw [Nat.mod_eq_of_lt l];exact h⟩
    exact ⟨0,fun u => False.elim (z u)⟩
  refine ⟨fun j => if j=q then i else Classical.choose (poss j),by simp [Nat.mod_eq_of_lt i0],?_⟩
  intro j hj e
  simp only [if_neg e]
  rcases List.mem_cons.mp hj with rfl|v
  · have u := Ne.symm e
    simp only [gain,if_neg u,ite_true]
    repeat' split
    all_goals omega
  exact Classical.choose_spec (poss j) v e

theorem rev_sum (h : 0<c+d) (s : Nat) :
    rev c d ((c+d)*s)=c*s := by
  simpa [rev] using rev_shift h 0 s

theorem rev_delta (h : 0<c+d) (i : Nat) :
    rev c d (i+1)-rev c d i = rev c d (i%(c+d)+1)-rev c d (i%(c+d)) := by
  have f := (rev_res h i).1
  have g := Nat.mod_add_div i (c+d)
  rw [show i+1=i%(c+d)+1+(c+d)*(i/(c+d)) by omega,rev_shift h,f]
  omega

theorem red_delta (h : 0<c+d) (i : Nat) :
    rev c d (i+1)=rev c d i + (rev c d (i%(c+d)+1)-rev c d (i%(c+d))) ∧
    rev c d (i%(c+d)+1)-rev c d (i%(c+d))≤1 := by
  have g := rev_step h i
  have := rev_delta h i
  omega

/-- Absolute time, red count and reverse-index, for a direct chain entry. -/
def Early (F : Rig) (c d t r i : Nat) :=
  ∃ h, i<c+d ∧ t=2*F.addr c d+1+h ∧ (h+i)%(c+d)=0 ∧
    r+rev c d i=2*F.addr c d+rev c d (h+i)

theorem early_error (e : F.Early c d t r i) (v : 0<c+d) :
    ∃ h s, t=2*F.addr c d+1+h ∧ r=2*F.addr c d+s ∧
      h*c≤s*(c+d) ∧ s*(c+d)<h*c+(c+d) := by
  obtain ⟨h,hr,ht,eq,g⟩ := e
  have m := rev_mon v (show i≤h+i by omega)
  refine ⟨h,rev c d (h+i)-rev c d i,ht,by omega,?_⟩
  have y := Nat.mod_add_div (h+i) (c+d)
  rw [eq,Nat.zero_add] at y
  have b := congrArg (fun t => t*c) y
  dsimp only at b
  rw [Nat.mul_assoc,Nat.mul_comm ((h+i)/(c+d)),Nat.add_mul h i c] at b
  have f := rev_sum v ((h+i)/(c+d))
  rw [y] at f
  have u := Nat.mod_add_div (i*c) (c+d)
  have l := Nat.mod_lt (i*c) v
  rw [Nat.sub_mul,Nat.mul_comm (rev _ _ (h+i)),Nat.mul_comm (rev c d i),f]
  unfold rev at *
  omega

theorem early_slot (e : F.Early c d t r i) (e' : F.Early c d t s j) : i=j := by
  obtain ⟨h,h1,h2,h3,_⟩ := e
  obtain ⟨l,l1,l2,l3,_⟩ := e'
  have dd := Nat.mod_add_div (h+i) (c+d)
  have := Nat.mod_add_div (l+j) (c+d)
  by_cases a : (h+i)/(c+d)=(l+j)/(c+d)
  · rw [a] at dd;omega
  rcases Nat.lt_or_ge ((h+i)/(c+d)) ((l+j)/(c+d)) with u|u
  · have g := Nat.mul_le_mul_left (c+d) u
    rw [Nat.mul_succ] at g;omega
  have g := Nat.mul_le_mul_left (c+d) (show (l+j)/(c+d)+1≤(h+i)/(c+d) by omega)
  rw [Nat.mul_succ] at g;omega

theorem early_few (e : F.Early c d t r i) (w : (c,d)∈F.B) :
    r<t ∧ 2*r≤t+2*F.B.length := by
  obtain ⟨h,s,a,b,_,l⟩ := early_error e (vpos w)
  obtain ⟨g,_,_,u⟩ := low w
  have f : s≤h := by
    by_cases m : s≤h
    · exact m
    have y := Nat.mul_le_mul_right (c+d) (show h+1≤s by omega)
    rw [Nat.succ_mul,Nat.mul_add] at y;omega
  have z := Nat.mul_le_mul_left h (show 2*c≤c+d by omega)
  have x : 2*s≤h+1 := by
    have m := Nat.mul_lt_mul_of_pos_left l (by decide : 0<2)
    rw [Nat.mul_add 2,Nat.mul_left_comm 2 h c,←Nat.mul_assoc 2 s] at m
    apply Nat.le_of_lt_succ
    apply Nat.lt_of_mul_lt_mul_right (a:=c+d)
    rw [show (h+1).succ=h+2 by omega,Nat.add_mul]
    omega
  omega

end Rig
end ILR.Joint.Previsit
