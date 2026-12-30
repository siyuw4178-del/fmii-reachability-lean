import ILR.Bounds.Machine

namespace ILR.Joint.Bridge
open Free
variable {a b c d i j k l n m x y r s t : Nat} {A B : Row}
variable {D : Machine} {u v : Node} {q : Slot} {e : Bool}

def Match (D : Machine) (i j : Nat) : Node → Prop
  | .source => i=0 ∧ j=0
  | .hand t => 0<t ∧ t≤D.M ∧ ∃ p, i=D.R p t ∧ j=D.S p t
  | .shade t => 0<t ∧ t≤2*D.M ∧ i=D.maskRed t ∧ i+j=t
  | .feed t => 0<t ∧ t≤2*D.M-6 ∧ i=D.feedRed t ∧ i+j=t
  | .loc q => ∃ a b, Trip D.A D.B a b q ∧ i=D.U+3*a ∧ j=D.V+3*b
  | .one q e => ∃ a b, Trip D.A D.B a b q ∧ i=D.U+3*a+red e ∧ j=D.V+3*b+blue e
  | .two q e => ∃ a b, Trip D.A D.B a b q ∧ i=D.U+3*a+2*red e ∧ j=D.V+3*b+2*blue e
  | .finish => ∃ a b, Makes D.A D.B a b ∧ i=D.U+3*a+4 ∧ j=D.V+3*b
  | .dead => ∃ a b, Makes D.A D.B a b ∧ i=D.U+3*a+4 ∧ j=D.V+3*b+1

theorem Run.sound (h : Run D i j u) : Match D i j u := by
  induction h with
  | start => exact ⟨rfl,rfl⟩
  | @step i j r s u v f e ih =>
    have big := D.large
    have pos := D.pos
    have pos' := D.pos'
    cases e with
    | start =>
      obtain ⟨rfl,rfl⟩ := ih
      exact ⟨by decide,by omega,0,by simp [Machine.R],by simp [Machine.S]⟩
    | @time t _ _ ht bnd hv eq =>
      obtain ⟨_,_,p,rfl,rfl⟩ := ih
      simp only [Machine.R, Nat.mul_zero, Nat.zero_add] at eq
      exact ⟨by omega,by omega,p,by unfold Machine.R;omega,by unfold Machine.S;omega⟩
    | lap =>
      obtain ⟨_,_,p,rfl,rfl⟩ := ih
      refine ⟨by decide,by omega,p+1,?_,?_⟩
      · unfold Machine.R Machine.M;rw [Nat.mul_succ];omega
      unfold Machine.S Machine.M;rw [Nat.mul_succ];omega
    | @shade t _ _ bnd step eq =>
      refine ⟨by omega,by omega,?_⟩
      by_cases h : t=0
      · subst t
        simp only [prev,if_true,Match] at ih
        simp only [Machine.maskRed,Nat.zero_sub,Nat.min_zero] at eq
        unfold Machine.maskRed;omega
      simp only [prev,if_neg h,Match] at ih
      omega
    | @feed t _ _ bnd step eq =>
      refine ⟨by omega,by omega,?_⟩
      by_cases h : t=0
      · subst t
        simp only [prev,if_true,Match] at ih
        simp only [Machine.feedRed,Nat.zero_sub] at eq
        unfold Machine.feedRed;omega
      simp only [prev,if_neg h,Match] at ih
      omega
    | enter z =>
      obtain ⟨_,_,u,v⟩ := ih
      unfold Machine.feedRed Machine.M Machine.V at u
      unfold Machine.M at v
      exact ⟨0,0,.start z,by unfold Machine.U;omega,by unfold Machine.V;omega⟩
    | one =>
      obtain ⟨a,b,g,m,n⟩ := ih
      exact ⟨a,b,g,by omega,by omega⟩
    | two =>
      obtain ⟨a,b,g,m,n⟩ := ih
      exact ⟨a,b,g,by omega,by omega⟩
    | jump z =>
      obtain ⟨a,b,g,m,n⟩ := ih
      exact ⟨_,_,g.step z,by omega,by omega⟩
    | endgame =>
      obtain ⟨a,b,g,m,n⟩ := ih
      obtain ⟨p,e,h⟩ := g.exit
      exact ⟨p,b,h,by omega,by omega⟩
    | halt =>
      obtain ⟨a,b,g,m,n⟩ := ih
      exact ⟨a,b,g,by omega,by omega⟩

end ILR.Joint.Bridge
