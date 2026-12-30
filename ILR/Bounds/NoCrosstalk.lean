import ILR.Bounds.Pulse

namespace ILR.Joint.Bridge
open Free
variable {a b c d i j k l n m x y r s t : Nat} {A B : Row}

def Makes (A B : Row) (x y : Nat) :=
  ∃ u∈A, ∃ v∈B, competes u.1 u.2 v.1 v.2 x y

def Check (A B : Row) (x y : Nat) : Slot → Prop
  | .left a b i => ∃ k, (a,b)∈A ∧ x=front a b k ∧ y=k-front a b k ∧ i=k%(a+b)
  | .right c d j => ∀ l, j=l%(d+c) →
      ∃ p, x+(l-front d c l)=p+1 ∧ Makes A B p (y+front d c l)

theorem Trip.recognize {u : Slot} (h : Trip A B x y u) : Check A B x y u := by
  induction h with
  | start h => exact ⟨0,h,(front_zero _ _).symm,by simp,(Nat.zero_mod _).symm⟩
  | @step u v e x y f g ih =>
    cases g with
    | @left a b i ha bnd =>
      obtain ⟨k,_,rfl,rfl,rfl⟩ := ih
      have eq := color_step (a:=a) (b:=b) (by omega) k
      exact ⟨k+1,ha,eq.1.symm,eq.2.symm,mstep _ _⟩
    | @turn a b c d i j ha hb bi bj ok =>
      obtain ⟨k,_,rfl,rfl,rfl⟩ := ih
      intro l e
      subst j
      refine ⟨front a b k + (l-front d c l),?_,(a,b),ha,(c,d),hb,k,l,rfl,rfl,ok⟩
      simp [red,Nat.add_right_comm]
    | @right c d j hb bj =>
      intro l e
      subst j
      obtain ⟨p,r,s⟩ := ih (l+1) (mstep _ _)
      have z := color_step (a:=d) (b:=c) (by omega) l
      refine ⟨p,?_,?_⟩
      · simp only [red,blue,decide_eq_true_eq] at z ⊢
        split <;> split at z <;> omega
      · suffices y + blue (decide (d ≤ l % (d+c))) + front d c l = y + front d c (l+1) by
          rwa [this]
        simp only [red,blue,decide_eq_true_eq] at z ⊢
        split <;> split at z <;> omega

theorem Trip.exit (h : Trip A B x y (.right c d 0)) : ∃ p, x=p+1 ∧ Makes A B p y := by
  simpa [front_zero] using h.recognize 0 (Nat.zero_mod _).symm

theorem build_exit (z : Side r s A B) (g : Makes A B x y) :
    ∃ c d, Trip A B (x+1) y (.right c d 0) := by
  obtain ⟨⟨a,b⟩,ha,⟨c,d⟩,hb,i,j,hx,hy,gate⟩ := g
  have pos : 0<a+b := (strict_length (z.1 _ ha)).1
  have pos' : 0<d+c := by
    have h := (strict_length (z.2 _ hb)).2;dsimp at h;omega
  have w := Trip.step (left_run (B:=B) pos ha i)
    (.turn ha hb (Nat.mod_lt i pos) (Nat.mod_lt j pos') gate)
  have e := right_run pos' hb j w
  refine ⟨c,d,?_⟩
  dsimp at hx hy
  rw [hx,hy,Nat.add_right_comm (front a b i) _ 1]
  exact e

theorem complete_exit (z : Side r s A B) :
    (∃ c d, Trip A B (x+1) y (.right c d 0)) ↔ Makes A B x y := by
  constructor
  · rintro ⟨_,_,w⟩
    obtain ⟨p,e,h⟩ := w.exit
    rwa [show x=p by omega]
  exact build_exit z

end ILR.Joint.Bridge
