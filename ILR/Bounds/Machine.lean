import ILR.Bounds.NoCrosstalk

namespace ILR.Joint.Bridge
open Free
variable {a b c d i j k l n m x y r s t : Nat} {A B : Row}

structure Machine where
  A : Row
  B : Row
  x : Nat
  y : Nat
  pos : 0<x
  pos' : 0<y
  side : Side x y A B

inductive Node where
  | source
  | hand (t : Nat)
  | shade (t : Nat)
  | feed (t : Nat)
  | loc (s : Slot)
  | one (s : Slot) (e : Bool)
  | two (s : Slot) (e : Bool)
  | finish
  | dead
deriving DecidableEq

def Machine.M (D : Machine) := 3*D.x+3*D.y
def Machine.U (D : Machine) := 6*D.x-3
def Machine.V (D : Machine) := 6*D.y-2

def Machine.maskRed (D : Machine) (t : Nat) := min (6*D.x+1) (t-(3*D.y-1))
def Machine.feedRed (D : Machine) (t : Nat) := t - D.V

def Machine.R (D : Machine) (p t : Nat) := 3*D.x*p+min t (3*D.x+1)
def Machine.S (D : Machine) (p t : Nat) := 3*D.y*p+(t-(3*D.x+1))

def prev (make : Nat → Node) (t : Nat) := if t=0 then Node.source else make t

variable {D : Machine} {u v : Node} {q : Slot} {e : Bool}

/-- Pulse subdivision. The first two edges remember both the source slot and
    the colour. A fork is possible only at the last edge of a permitted pulse. -/
inductive Move (D : Machine) : Node → Nat → Nat → Node → Prop where
  | start : Move D .source 1 0 (.hand 1)
  | time {t i j} : 0<t → t<D.M → i+j=1 →
      D.R 0 t + i = D.R 0 (t+1) → Move D (.hand t) i j (.hand (t+1))
  | lap : Move D (.hand D.M) 0 1 (.hand 1)
  | shade {t i j} : t<2*D.M → i+j=1 →
      D.maskRed t+i=D.maskRed (t+1) →
      Move D (prev .shade t) i j (.shade (t+1))
  | feed {t i j} : t<2*D.M-6 → i+j=1 →
      D.feedRed t+i=D.feedRed (t+1) →
      Move D (prev .feed t) i j (.feed (t+1))
  | enter {a b} : (a,b)∈D.A →
      Move D (.feed (2*D.M-6)) 1 0 (.loc (.left a b 0))
  | one {s e} : Move D (.loc s) (red e) (blue e) (.one s e)
  | two {s e} : Move D (.one s e) (red e) (blue e) (.two s e)
  | jump {s e w} : Pulse D.A D.B s e w → Move D (.two s e) (red e) (blue e) (.loc w)
  | endgame {c d} : Move D (.loc (.right c d 0)) 1 0 .finish
  | halt : Move D .finish 0 1 .dead

inductive Run (D : Machine) : Nat → Nat → Node → Prop where
  | start : Run D 0 0 .source
  | step {p q i j u v} : Run D p q u → Move D u i j v → Run D (p+i) (q+j) v

theorem Machine.large (D : Machine) : 6≤D.M := by
  have := D.pos;have := D.pos';unfold Machine.M;omega

theorem Machine.length (D : Machine) (p t : Nat) : D.R p t+D.S p t=D.M*p+t := by
  unfold R S M;rw [Nat.add_mul];omega

theorem Move.len (h : Move D u i j v) : i+j=1 := by
  cases h <;> first | assumption | rfl | exact shade_len _

theorem Move.nonzero (h : Move D u i j v) : v≠.source := by cases h <;> simp

def nonHand : Node → Prop
  | .hand _ => False
  | _ => True

theorem Move.noReturn (h : Move D u i j v) (f : nonHand u) (g : u≠.source) :
    nonHand v := by
  cases h <;> simp [nonHand] at *

end ILR.Joint.Bridge
