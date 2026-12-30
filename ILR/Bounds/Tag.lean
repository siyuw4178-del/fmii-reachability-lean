import ILR.Bounds.Inventory

namespace ILR.Joint.Bridge
open Free
variable {a b c d i j k l n m x y r s t : Nat} {A B : Row}
variable {D : Machine} {u v : Node} {q : Slot} {e : Bool}
variable {p w z : Fin n}
open Classical

/-- A repeated vector does not create unbudgeted vertices: use the first
    occurrence. Unused indices become isolated vertices with private inputs. -/
def Tag (D : Machine) (u : Node) (p : Fin n) : Prop :=
  D.book[p.val]?=some u ∧ p.val=D.book.idxOf u ∧ u≠.source

theorem roundtrip (L : List Node) (h : u∈L) : L[L.idxOf u]?=some u := by
  induction L with
  | nil => contradiction
  | cons t L ih =>
    by_cases ht : t=u
    · subst t;simp
    simp only [List.idxOf_cons,beq_eq_false_iff_ne.mpr ht,cond_false,List.getElem?_cons_succ]
    exact ih ((List.mem_cons.mp h).resolve_left (Ne.symm ht))

theorem tag_of (room : D.book.length≤n) (h : u∈D.book) (nz : u≠.source) :
    ∃ p : Fin n, Tag D u p :=
  ⟨⟨D.book.idxOf u,Nat.lt_of_lt_of_le (List.idxOf_lt_length h) room⟩,roundtrip D.book h,rfl,nz⟩

theorem Tag.same (h : Tag D u p) (g : Tag D v p) : u=v :=
  Option.some.inj (h.1.symm.trans g.1)

theorem Tag.idx (h : Tag D u p) (g : Tag D u w) : p=w :=
  Fin.ext (h.2.1.trans g.2.1.symm)

def Link (D : Machine) (p : Fin n) (i j : Nat) (w : Fin n) :=
  ∃ u v, Tag D u p ∧ Tag D v w ∧ Move D u i j v
def Entry (D : Machine) (i j : Nat) (w : Fin n) :=
  ∃ v, Tag D v w ∧ Move D .source i j v

noncomputable def net (D : Machine) (n : Nat) : Graph n where
  red p w := decide (Link D p 1 0 w)
  blue p w := decide (Link D p 0 1 w)

noncomputable def main (D : Machine) (n : Nat) : InputSupport n where
  red w := decide (Entry D 1 0 w)
  blue w := decide (Entry D 0 1 w)

def Away (D : Machine) (p : Fin n) := ∀ t, ¬Tag D (.hand t) p

noncomputable def aux (D : Machine) (w : Fin n) : InputSupport n where
  red p := decide (Away D w ∧ p=w)
  blue := empty

noncomputable def ports (D : Machine) (n : Nat) : Inputs n (n+1) :=
  Fin.cases (main D n) (aux D)

theorem link_edge (h : Link D p i j w) : Edge (net D n) p w i j := by
  obtain ⟨u,v,f,g,e⟩ := h
  have := e.len
  rcases (show i=1 ∧ j=0 ∨ i=0 ∧ j=1 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .red (by simp only [net,decide_eq_true_eq];exact ⟨u,v,f,g,e⟩)
  exact .blue (by simp only [net,decide_eq_true_eq];exact ⟨u,v,f,g,e⟩)

theorem entry_walk (h : Entry D i j w) : InputWalk (net D n) (main D n) i j w := by
  obtain ⟨u,f,e⟩ := h
  have := e.len
  rcases (show i=1 ∧ j=0 ∨ i=0 ∧ j=1 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .red (.start (by simp only [main,decide_eq_true_eq];exact ⟨u,f,e⟩))
  exact .blue (.start (by simp only [main,decide_eq_true_eq];exact ⟨u,f,e⟩))

theorem append_edge {G : Graph n} {I : InputSupport n}
    (f : InputWalk G I x y p) (e : Edge G p w i j) : InputWalk G I (x+i) (y+j) w := by
  cases f with
  | red z => rw [Nat.add_right_comm _ 1 _];exact .red (e.append z)
  | blue z => rw [Nat.add_right_comm _ 1 _];exact .blue (e.append z)

theorem run_to_walk (room : D.book.length≤n) (h : Run D i j u) (e : Tag D u p) :
    InputWalk (net D n) (main D n) i j p := by
  induction h generalizing p with
  | start => exact False.elim (e.2.2 rfl)
  | @step i j a b u v f g ih =>
    by_cases hz : u=.source
    · subst u
      obtain ⟨rfl,rfl⟩ := f.sound
      simpa using entry_walk (D:=D) (i:=a) (j:=b) (w:=p) ⟨v,e,g⟩
    obtain ⟨w,tw⟩ := tag_of room (f.mem hz) hz
    exact append_edge (ih tw) (link_edge ⟨u,v,tw,e,g⟩)

end ILR.Joint.Bridge
