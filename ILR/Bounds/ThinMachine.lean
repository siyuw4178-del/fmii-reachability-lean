import ILR.Bounds.OrbitDyad

namespace ILR.Joint.Direct.Thin
open Free Spectrum
open Bridge (Slot red blue shade_len front front_zero color_step mstep lcmList list_spec list_pos aligned_prefix slots slots_len)
variable {a b c d i j k l n m x y r s t p z Y : Nat} {A B : Row} {L : List Nat}


def Safe (F : Rig) := F.x*(F.W*F.W) ≤ F.Q

/-- Number of full hand laps needed to clear the one-colour masks. -/
def order (F : Rig) := Nat.lcm F.Q F.x / F.x
def trigger (F : Rig) := Nat.lcm F.P (order F)
def finish (F : Rig) := F.M*trigger F+1

theorem lcm_pos {u v : Nat} (g : 0<u) (h : 0<v) : 0<Nat.lcm u v := by
  exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))

theorem order_pos (F : Rig) : 0<order F :=
  Nat.div_pos (Nat.le_of_dvd (lcm_pos (period_pos _) F.pos) (Nat.dvd_lcm_right _ _)) F.pos

theorem trigger_pos (F : Rig) : 0<trigger F := lcm_pos F.Ppos (order_pos F)

theorem trigger_spec (F : Rig) (k : Nat) :
    trigger F∣k ↔ F.P∣k ∧ F.Q∣F.x*k := by
  have eq : F.x*order F=Nat.lcm F.Q F.x := Nat.mul_div_cancel' (Nat.dvd_lcm_right _ _)
  constructor
  · intro h
    have m : order F ∣ k := Nat.dvd_trans (Nat.dvd_lcm_right _ _) h
    have u := Nat.mul_dvd_mul_left F.x m
    rw [eq] at u
    exact ⟨Nat.dvd_trans (Nat.dvd_lcm_left _ _) h,Nat.dvd_trans (Nat.dvd_lcm_left _ _) u⟩
  rintro ⟨p,q⟩
  refine Nat.lcm_dvd p (Nat.dvd_of_mul_dvd_mul_left F.pos ?_)
  rw [eq];exact Nat.lcm_dvd q (Nat.dvd_mul_right _ _)

theorem Safe.late {F : Rig} (h : Safe F) (hk : 0<k) (q : F.Q∣F.x*k) : F.W*F.W ≤ k :=
  Nat.le_of_mul_le_mul_left (Nat.le_trans h (Nat.le_of_dvd (Nat.mul_pos F.pos hk) q)) F.pos

inductive Node where
  | source
  | hand (t : Nat)
  | loc (s : Slot)
  | gate (z l : Nat)
  | dead
  | block
deriving DecidableEq

variable {F : Rig} {u v : Node} {q : Slot} {e : Bool}


/-- All branches start with the same red support. The gate cycles are
    purely red. Only a nonzero residue permits entry into the blue loop.
    The private blocker has no incoming edge from the main component. -/
inductive Move (F : Rig) : Node → Nat → Nat → Node → Prop where
  | start : Move F .source 1 0 (.hand 1)
  | time {t i j} : 0<t → t<F.M → i+j=1 →
      F.R 0 t + i = F.R 0 (t+1) → Move F (.hand t) i j (.hand (t+1))
  | lap : Move F (.hand F.M) 1 0 (.hand 1)
  | enter {a b} : (a,b)∈F.A → Move F .source 1 0 (.loc (.left a b 0))
  | jump {s e w} : Turn F s e w → Move F (.loc s) (red e) (blue e) (.loc w)
  | entry {z} : 0<z → z≤F.k → Move F .source 1 0 (.gate z 0)
  | spin {z l} : Move F (.gate z l) 1 0 (.gate z ((l+1)%z))
  | halt {z l} : l≠0 → Move F (.gate z l) 0 1 .dead
  | fill : Move F .dead 0 1 .dead
  | holdR : Move F .block 1 0 .block
  | holdB : Move F .block 0 1 .block

inductive Run (F : Rig) : Nat → Nat → Node → Prop where
  | start : Run F 0 0 .source
  | step {p q i j u v} : Run F p q u → Move F u i j v → Run F (p+i) (q+j) v

theorem Move.len (h : Move F u i j v) : i+j=1 := by
  cases h <;> first | assumption | rfl | exact shade_len _

theorem Move.red_in (h : Move F u i j v) (b : i=0) (eq : v=.hand 1) : False := by
  cases h <;> simp at * <;> omega

def Match (F : Rig) (i j : Nat) : Node → Prop
  | .source => i=0 ∧ j=0
  | .hand t => 0<t ∧ t≤F.M ∧ ∃ p, i=F.R p t ∧ j=F.S p t
  | .loc q => ∃ a, Pass F a j q ∧ i=a+1
  | .gate z l => 0<z ∧ z≤F.k ∧ j=0 ∧ ∃ a, i=a+1 ∧ l=a%z
  | .dead => 0<j ∧ ∃ a, i=a+1 ∧ ¬F.Q∣a
  | .block => False

theorem Run.sound (h : Run F i j u) : Match F i j u := by
  induction h with
  | start => exact ⟨rfl,rfl⟩
  | @step i j r s u v f e ih =>
    have big := F.large
    have pos := F.pos
    have pos' := F.pos'
    cases e with
    | start =>
      obtain ⟨rfl,rfl⟩ := ih
      exact ⟨by decide,by omega,0,by simp [Rig.R];omega,by simp [Rig.S];omega⟩
    | @time t _ _ ht bnd hv eq =>
      obtain ⟨_,_,p,rfl,rfl⟩ := ih
      simp only [Rig.R, Nat.mul_zero, Nat.zero_add] at eq
      exact ⟨by omega,by omega,p,by unfold Rig.R;omega,by unfold Rig.S;omega⟩
    | lap =>
      obtain ⟨_,_,p,rfl,rfl⟩ := ih
      refine ⟨by decide,by omega,p+1,?_,?_⟩
      · unfold Rig.R Rig.M;rw [Nat.mul_succ];omega
      unfold Rig.S Rig.M;rw [Nat.mul_succ];omega

    | enter z =>
      obtain ⟨rfl,rfl⟩ := ih
      exact ⟨0,.start z,rfl⟩
    | jump z =>
      obtain ⟨a,g,m⟩ := ih
      exact ⟨_,g.step z,by omega⟩
    | entry hz sz =>
      obtain ⟨rfl,rfl⟩ := ih
      exact ⟨hz,sz,rfl,0,rfl,by simp⟩
    | spin =>
      obtain ⟨hz,sz,rfl,p,rfl,rfl⟩ := ih
      exact ⟨hz,sz,rfl,p+1,rfl,mstep _ _⟩
    | halt ban =>
      obtain ⟨hz,sz,rfl,p,rfl,rfl⟩ := ih
      exact ⟨by decide,p,rfl,fun h => ban (Nat.mod_eq_zero_of_dvd
        (Nat.dvd_trans (period_dvd hz sz) h))⟩
    | fill =>
      obtain ⟨ht,p,rfl,bad⟩ := ih
      exact ⟨by omega,p,rfl,bad⟩
    | holdR | holdB => exact False.elim ih

end ILR.Joint.Direct.Thin
