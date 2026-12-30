import ILR.Bounds.OrbitInventory

namespace ILR.Joint.Direct
open Free
open Bridge (Slot)
variable {a b c d i j k l n m x y r s t : Nat} {A B : Row}
variable {F : Rig} {u v : Node} {q : Slot} {e : Bool}
variable {p w z : Fin n}
open Classical

/-- A repeated vector does not create unbudgeted vertices: use the first
    occurrence. Unused indices become isolated vertices with private inputs. -/
def Index (F : Rig) (u : Node) (p : Fin n) : Prop :=
  F.book[p.val]?=some u ∧ p.val=F.book.idxOf u ∧ u≠.source

theorem roundtrip (L : List Node) (h : u∈L) : L[L.idxOf u]?=some u := by
  induction L with
  | nil => contradiction
  | cons t L ih =>
    by_cases ht : t=u
    · subst t;simp
    simp only [List.idxOf_cons,beq_eq_false_iff_ne.mpr ht,cond_false,List.getElem?_cons_succ]
    exact ih ((List.mem_cons.mp h).resolve_left (Ne.symm ht))

theorem tag_of (room : F.book.length≤n) (h : u∈F.book) (nz : u≠.source) :
    ∃ p : Fin n, Index F u p :=
  ⟨⟨F.book.idxOf u,Nat.lt_of_lt_of_le (List.idxOf_lt_length h) room⟩,roundtrip F.book h,rfl,nz⟩

theorem Index.same (h : Index F u p) (g : Index F v p) : u=v :=
  Option.some.inj (h.1.symm.trans g.1)

theorem Index.idx (h : Index F u p) (g : Index F u w) : p=w :=
  Fin.ext (h.2.1.trans g.2.1.symm)

def Link (F : Rig) (p : Fin n) (i j : Nat) (w : Fin n) :=
  ∃ u v, Index F u p ∧ Index F v w ∧ Move F u i j v
def Entry (F : Rig) (i j : Nat) (w : Fin n) :=
  ∃ v, Index F v w ∧ Move F .source i j v

noncomputable def net (F : Rig) (n : Nat) : Graph n where
  red p w := decide (Link F p 1 0 w)
  blue p w := decide (Link F p 0 1 w)

noncomputable def main (F : Rig) (n : Nat) : InputSupport n where
  red w := decide (Entry F 1 0 w)
  blue w := decide (Entry F 0 1 w)

def Away (F : Rig) (p : Fin n) := ∀ t, ¬Index F (.hand t) p

noncomputable def aux (F : Rig) (w : Fin n) : InputSupport n where
  red p := decide (Away F w ∧ p=w)
  blue := empty

noncomputable def ports (F : Rig) (n : Nat) : Inputs n (n+1) :=
  Fin.cases (main F n) (aux F)

theorem link_edge (h : Link F p i j w) : Edge (net F n) p w i j := by
  obtain ⟨u,v,f,g,e⟩ := h
  have := e.len
  rcases (show i=1 ∧ j=0 ∨ i=0 ∧ j=1 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .red (by simp only [net,decide_eq_true_eq];exact ⟨u,v,f,g,e⟩)
  exact .blue (by simp only [net,decide_eq_true_eq];exact ⟨u,v,f,g,e⟩)

theorem entry_walk (h : Entry F i j w) : InputWalk (net F n) (main F n) i j w := by
  obtain ⟨u,f,e⟩ := h
  have := e.len
  rcases (show i=1 ∧ j=0 ∨ i=0 ∧ j=1 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .red (.start (by simp only [main,decide_eq_true_eq];exact ⟨u,f,e⟩))
  exact .blue (.start (by simp only [main,decide_eq_true_eq];exact ⟨u,f,e⟩))

theorem run_to_walk (room : F.book.length≤n) (h : Run F i j u) (e : Index F u p) :
    InputWalk (net F n) (main F n) i j p := by
  induction h generalizing p with
  | start => exact False.elim (e.2.2 rfl)
  | @step i j a b u v f g ih =>
    by_cases hz : u=.source
    · subst u
      obtain ⟨rfl,rfl⟩ := f.sound
      simpa using entry_walk (F:=F) (i:=a) (j:=b) (w:=p) ⟨v,e,g⟩
    obtain ⟨w,tw⟩ := tag_of room (f.mem hz) hz
    exact Bridge.append_edge (ih tw) (link_edge ⟨u,v,tw,e,g⟩)

end ILR.Joint.Direct
