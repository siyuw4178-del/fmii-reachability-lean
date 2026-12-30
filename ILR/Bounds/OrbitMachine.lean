import ILR.Bounds.OrbitSafety

namespace ILR.Joint.Direct
open Free Spectrum
open Bridge (Slot red blue shade_len front front_zero color_step mstep lcmList list_spec list_pos aligned_prefix slots slots_len)
variable {a b c d i j k l n m x y r s t p z Y : Nat} {A B : Row} {L : List Nat}

inductive Node where
  | source
  | hand (t : Nat)
  | shade (t : Nat)
  | feed (t : Nat)
  | loc (s : Slot)
  | prism (z l t : Nat)
  | dead
deriving DecidableEq

def Rig.maskRed (F : Rig) (t : Nat) := t-(F.y+1)
def Rig.feedRed (F : Rig) (t : Nat) := t-F.y
def Rig.R (F : Rig) (p t : Nat) := F.x*p+min t F.x
def Rig.S (F : Rig) (p t : Nat) := F.y*p+(t-F.x)

theorem Rig.length (F : Rig) (p t : Nat) : F.R p t+F.S p t=F.M*p+t := by
  unfold R S M;rw [Nat.add_mul];omega

theorem Rig.end_col (F : Rig) (p : Nat) :
    F.R p F.M=F.x*p+F.x ∧ F.S p F.M=F.y*p+F.y := by
  unfold R S M;omega

theorem Rig.final_col (F : Rig) (p : Nat) :
    F.R p (F.M-1)=F.x*p+F.x ∧ F.S p (F.M-1)=F.y*p+F.y-1 := by
  have := F.pos'
  unfold R S M;omega

def prev (make : Nat → Node) (t : Nat) := if t=0 then Node.source else make t

variable {F : Rig} {u v : Node} {q : Slot} {e : Bool}

/-- Main clock, early masks and direct two-colour rings.  The feeder
    for the short masks is shared: there are no edges back into it. -/
inductive Move (F : Rig) : Node → Nat → Nat → Node → Prop where
  | start : Move F .source 1 0 (.hand 1)
  | time {t i j} : 0<t → t<F.M → i+j=1 →
      F.R 0 t + i = F.R 0 (t+1) → Move F (.hand t) i j (.hand (t+1))
  | lap : Move F (.hand F.M) 1 0 (.hand 1)
  | shade {t i j} : t<F.M → i+j=1 →
      F.maskRed t+i=F.maskRed (t+1) →
      Move F (prev .shade t) i j (.shade (t+1))
  | feed {t i j} : t<F.M-1 → i+j=1 →
      F.feedRed t+i=F.feedRed (t+1) →
      Move F (prev .feed t) i j (.feed (t+1))
  | enter {a b} : (a,b)∈F.A →
      Move F (.feed (F.M-1)) 1 0 (.loc (.left a b 0))
  | jump {s e w} : Turn F s e w → Move F (.loc s) (red e) (blue e) (.loc w)
  | entry {z} : 0<z → z≤F.k →
      Move F (.shade F.M) 1 0 (.prism z 0 1)
  | tick {z l t i j} : 0<t → t<F.M → i+j=1 →
      F.R 0 t + i = F.R 0 (t+1) → Move F (.prism z l t) i j (.prism z l (t+1))
  | spin {z l} : Move F (.prism z l F.M) 1 0 (.prism z ((l+1)%z) 1)
  | halt {z l} : (l+1)%z≠0 → Move F (.prism z l (F.M-1)) 1 0 .dead

inductive Run (F : Rig) : Nat → Nat → Node → Prop where
  | start : Run F 0 0 .source
  | step {p q i j u v} : Run F p q u → Move F u i j v → Run F (p+i) (q+j) v

theorem Move.len (h : Move F u i j v) : i+j=1 := by
  cases h <;> first | assumption | rfl | exact shade_len _

theorem Move.nonzero (h : Move F u i j v) : v≠.source := by cases h <;> simp

def nonHand : Node → Prop
  | .hand _ => False
  | _ => True

theorem Move.noReturn (h : Move F u i j v) (f : nonHand u) (g : u≠.source) :
    nonHand v := by
  cases h <;> simp [nonHand] at *

end ILR.Joint.Direct
