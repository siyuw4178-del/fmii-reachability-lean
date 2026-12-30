import ILR.Bounds.RunSound

namespace ILR.Joint.Bridge
open Free
variable {a b c d i j k l n m x y r s t : Nat} {A B : Row}
variable {D : Machine} {u v : Node} {q : Slot} {e : Bool}

theorem advance (D : Machine) (p : Nat)
    (h : Run D (D.R p 1) (D.S p 1) (.hand 1)) (ht : 0<t) (bnd : t≤D.M) :
    Run D (D.R p t) (D.S p t) (.hand t) := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases z : t=0
    · subst t;exact h
    have pos : 0<t := by omega
    let i := D.R 0 (t+1)-D.R 0 t
    have e : D.R 0 t+i=D.R 0 (t+1) ∧ i≤1 := by
      simp only [i,Machine.R,Nat.mul_zero,Nat.zero_add];omega
    have g := Run.step (ih pos (by omega)) (.time pos (by omega)
      (show i+(1-i)=1 by omega) e.1)
    rw [show D.R p t+i = D.R p (t+1) by unfold Machine.R at *;omega,
        show D.S p t+(1-i) = D.S p (t+1) by unfold Machine.R Machine.S at *;omega] at g
    exact g

theorem hand_run (D : Machine) (p : Nat) (ht : 0<t) (bnd : t≤D.M) :
    Run D (D.R p t) (D.S p t) (.hand t) := by
  apply advance D p _ ht bnd
  induction p with
  | zero => simpa [Machine.R,Machine.S] using (Run.step (D:=D) .start .start)
  | succ p ih =>
    have g := Run.step (advance D p ih (by omega : 0<D.M) (Nat.le_refl _)) .lap
    have := D.pos'
    rw [show D.R p D.M+0 = D.R (p+1) 1 by
          unfold Machine.R Machine.M;rw [Nat.mul_succ];omega,
        show D.S p D.M+1 = D.S (p+1) 1 by
          unfold Machine.S Machine.M;rw [Nat.mul_succ];omega] at g
    exact g

theorem bar_run (D : Machine) (t : Nat) (bnd : t≤2*D.M) :
    Run D (D.maskRed t) (t-D.maskRed t) (prev .shade t) := by
  induction t with
  | zero => simpa [Machine.maskRed,prev] using (Run.start (D:=D))
  | succ t ih =>
    let i := D.maskRed (t+1)-D.maskRed t
    have e : D.maskRed t+i=D.maskRed (t+1) ∧ i≤1 := by
      unfold i Machine.maskRed;omega
    have g := Run.step (ih (by omega)) (.shade (by omega)
      (show i+(1-i)=1 by omega) e.1)
    rw [e.1,show t-D.maskRed t+(1-i) = t+1-D.maskRed (t+1) by
      unfold Machine.maskRed at *;omega] at g
    simpa [prev] using g

theorem feeder_run (D : Machine) (t : Nat) (bnd : t≤2*D.M-6) :
    Run D (D.feedRed t) (t-D.feedRed t) (prev .feed t) := by
  induction t with
  | zero => simpa [Machine.feedRed,prev] using (Run.start (D:=D))
  | succ t ih =>
    let i := D.feedRed (t+1)-D.feedRed t
    have e : D.feedRed t+i=D.feedRed (t+1) ∧ i≤1 := by
      unfold i Machine.feedRed;omega
    have g := Run.step (ih (by omega)) (.feed (by omega)
      (show i+(1-i)=1 by omega) e.1)
    rw [e.1,show t-D.feedRed t+(1-i) = t+1-D.feedRed (t+1) by
      unfold Machine.feedRed at *;omega] at g
    simpa [prev] using g

theorem enter_run (h : (a,b)∈D.A) : Run D D.U D.V (.loc (.left a b 0)) := by
  have g := feeder_run D (2*D.M-6) (Nat.le_refl _)
  have := D.large
  have := D.pos
  have := D.pos'
  rw [prev,if_neg (by omega)] at g
  have e := Run.step g (.enter h)
  rw [show D.feedRed (2*D.M-6)+1=D.U by unfold Machine.feedRed Machine.U Machine.V Machine.M;omega,
      show 2*D.M-6-D.feedRed (2*D.M-6)+0=D.V by unfold Machine.feedRed Machine.V Machine.M;omega] at e
  exact e

theorem Trip.expand (h : Trip D.A D.B i j q) : Run D (D.U+3*i) (D.V+3*j) (.loc q) := by
  induction h with
  | start h => simpa using enter_run (D:=D) h
  | @step u v e i j f g ih =>
    have z := Run.step (Run.step (Run.step ih (.one (e:=e))) .two) (.jump g)
    rw [show D.U+3*i+red e+red e+red e=D.U+3*(i+red e) by omega,
        show D.V+3*j+blue e+blue e+blue e=D.V+3*(j+blue e) by omega] at z
    exact z

theorem dead_run (h : Makes D.A D.B i j) :
    Run D (D.U+3*i+4) (D.V+3*j+1) .dead := by
  obtain ⟨c,d,e⟩ := build_exit D.side h
  have z := Run.step (Run.step (Trip.expand (D:=D) e) .endgame) .halt
  rwa [show D.U+3*(i+1)+1+0=D.U+3*i+4 by omega] at z

end ILR.Joint.Bridge
