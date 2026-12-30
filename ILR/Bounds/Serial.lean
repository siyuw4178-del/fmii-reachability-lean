import ILR.Bounds.GraphLower

namespace ILR.Joint.Serial

/-- Serialization only needs these hypotheses on a marked single-channel core.
A second port or a separate leaf for every state is NOT part of the output. -/
structure Plan (n : Nat) where
  G : Graph n
  I : InputSupport n
  h : Fin n
  away : Fin n → Prop
  closed : ∀ w p i j, away w → Walk G (single w) i j p → away p
  safe : ¬away h
  red : ∀ p, G.red h p ≠ true
  blue : ∀ p, G.blue h p = true ↔ I.red p = true
  early : ∀ p, ¬away p → p≠h → ∃ i j, i+j≤n ∧ IsPoint (inputSet G I i j) p

inductive Phase where
  | root | B | BB | BBB | BBR
  deriving DecidableEq

def Phase.r : Phase → Nat
  | .BBR => 1
  | _ => 0

def Phase.s : Phase → Nat
  | .root => 0
  | .B => 1
  | .BB => 2
  | .BBB => 3
  | .BBR => 2

def Phase.k : Phase → Nat
  | .root => 0
  | .B => 1
  | .BB => 2
  | .BBB => 3
  | .BBR => 4

inductive Place (n : Nat) where
  | stem (i : Nat)
  | code (i : Nat)
  | pad (i : Nat)
  | stage (p : Fin n) (f : Phase)

open Bridge
variable {n L i j k a b r s t N : Nat} {p q w : Fin n} {C : Plan n}
  {u v : Place n} {f g : Phase}

/-- Address spacing 4; the red prefix is longer than the first clock sweep. -/
def addr (p : Fin n) := 2*n+9+4*p.val

theorem addr_room (room : 6*n+5≤L) (p : Fin n) : addr p ≤ L := by
  unfold addr;omega

theorem Phase.small (f : Phase) :
    f.r≤1 ∧ f.s≤3 ∧ f.r+f.s≤3 ∧ f.k<5 := by cases f <;> decide

theorem phases (u : 2*i+f.r=2*a+g.r)
    (v : 2*i+4*j+f.s=2*a+4*b+g.s) :
    i=a ∧ j=b ∧ f=g := by
  have z := f.small
  have y := g.small
  refine ⟨by omega,by omega,?_⟩
  have x : f.r=g.r := by omega
  have w : f.s=g.s := by omega
  cases f <;> cases g <;> simp_all [Phase.r,Phase.s]

/-- R becomes BBRR and B becomes BBBB. The prefix BB is shared by
    the two choices, and only the final edge may have several successors. -/
inductive Arc (C : Plan n) (L : Nat) : Place n → Nat → Nat → Place n → Prop where
  | stem {t} : t<11 → Arc C L (.stem t) 0 1 (.stem (t+1))
  | codeStart : 0<L → Arc C L (.stem 0) 1 0 (.code 1)
  | code {t} : 0<t → t<L → Arc C L (.code t) 1 0 (.code (t+1))
  | pad1 : Arc C L (.stem 6) 1 0 (.pad 1)
  | pad2 : Arc C L (.pad 1) 1 0 (.pad 2)
  | initial : Arc C L (.pad 2) 0 1 (.stage C.h .B)
  | inject {p} : C.I.blue p=true → Arc C L (.stem 11) 0 1 (.stage p .root)
  | marker {p} : C.away p → Arc C L (.code (addr p)) 0 1 (.stage p .root)
  | B {p} : Arc C L (.stage p .root) 0 1 (.stage p .B)
  | BB {p} : Arc C L (.stage p .B) 0 1 (.stage p .BB)
  | BBB {p} : Arc C L (.stage p .BB) 0 1 (.stage p .BBB)
  | BBR {p} : Arc C L (.stage p .BB) 1 0 (.stage p .BBR)
  | R {p q} : C.G.red p q=true → Arc C L (.stage p .BBR) 1 0 (.stage q .root)
  | U {p q} : C.G.blue p q=true → Arc C L (.stage p .BBB) 0 1 (.stage q .root)

inductive Path (C : Plan n) (L : Nat) : Nat → Nat → Place n → Prop where
  | start : Path C L 0 0 (.stem 0)
  | last {i j a b u v} : Path C L i j u → Arc C L u a b v → Path C L (i+a) (j+b) v

/-- The ghost offset (2,6) is only for reaching internal states of h.
    There is no walk to the base copy of h at this offset. -/
inductive Base (C : Plan n) : Nat → Nat → Fin n → Prop where
  | main {i j p} : InputWalk C.G C.I i j p → Base C (2*i) (8+2*i+4*j) p
  | aux {w p i j} : C.away w → Walk C.G (single w) i j p →
      Base C (addr w+2*i) (1+2*i+4*j) p
  | ghost : Base C 2 6 C.h

theorem positive (h : InputWalk C.G C.I i j p) : 0<i+j := by
  cases h <;> omega

theorem Base.red (h : Base C i j p) (e : C.G.red p q=true) :
    Base C (i+2) (j+2) q := by
  cases h with
  | @main a b _ v =>
    simpa only [Nat.mul_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      (Base.main (C:=C) (append_edge v (.red e)))
  | @aux w _ a b g v =>
    simpa only [Nat.mul_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      (Base.aux (C:=C) g (v.red e))
  | ghost => exact False.elim (C.red _ e)

theorem Base.blue (h : Base C i j p) (e : C.G.blue p q=true) :
    Base C i (j+4) q := by
  cases h with
  | main v =>
    simpa only [Nat.add_zero,Nat.mul_succ,Nat.add_assoc] using
      (Base.main (C:=C) (append_edge v (.blue e)))
  | aux g v =>
    simpa only [Nat.mul_succ,Nat.add_assoc] using
      (Base.aux (C:=C) g (v.blue e))
  | ghost => exact .main (i:=1) (j:=0) (.red (.start ((C.blue _).mp e)))

end ILR.Joint.Serial
