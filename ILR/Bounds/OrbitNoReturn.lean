import ILR.Bounds.OrbitIndex

namespace ILR.Joint.Direct
open Free
open Bridge (Slot)
variable {a b c d i j k l n m x y r s t : Nat} {A B : Row}
variable {F : Rig} {u v : Node} {q : Slot} {e : Bool}
variable {p w z : Fin n}
open Classical

theorem unroll {U : Support n} (h : Walk (net F n) U i j p)
    (start : ∀ w, U w=true → Entry F x y w) :
    ∃ u, Index F u p ∧ Run F (i+x) (j+y) u := by
  induction h with
  | start e =>
    obtain ⟨u,f,g⟩ := start _ e
    exact ⟨u,f,.step .start g⟩
  | red _ g ih =>
    simp only [net,decide_eq_true_eq] at g
    obtain ⟨u,f,z⟩ := ih
    obtain ⟨u',v,a,b,e⟩ := g
    rw [Index.same a f] at e
    rw [Nat.add_right_comm _ 1]
    exact ⟨v,b,z.step e⟩
  | blue _ g ih =>
    simp only [net,decide_eq_true_eq] at g
    obtain ⟨u,f,z⟩ := ih
    obtain ⟨u',v,a,b,e⟩ := g
    rw [Index.same a f] at e
    rw [Nat.add_right_comm _ 1]
    exact ⟨v,b,z.step e⟩

theorem walk_to_run (g : InputWalk (net F n) (main F n) i j p) :
    ∃ u, Index F u p ∧ Run F i j u := by
  cases g with
  | red g => exact unroll (x:=1) (y:=0) g (by simp [main])
  | blue g => exact unroll (x:=0) (y:=1) g (by simp [main])

theorem main_iff (room : F.book.length≤n) (tag : Index F u p) :
    IsPoint (inputSet (net F n) (main F n) i j) p ↔ Alone F i j u := by
  constructor
  · intro h
    obtain ⟨u',a,z⟩ := walk_to_run (inputWalk_complete _ _ _ _ _ h.hit)
    rw [a.same tag] at z
    refine ⟨z,?_⟩
    intro v g
    have nz : v≠.source := by
      intro q
      subst v
      obtain ⟨rfl,rfl⟩ := g.sound
      have m := h.hit
      simp [inputSet,empty] at m
    obtain ⟨w,tw⟩ := tag_of room (g.mem nz) nz
    have h' := inputWalk_sound _ _ (run_to_walk room g tw)
    rw [h w] at h'
    have : w=p := by simpa [single] using h'
    subst w;exact tw.same tag
  intro h w
  by_cases eq : w=p
  · subst w
    simpa [single] using inputWalk_sound _ _ (run_to_walk room h.1 tag)
  have ne : inputSet (net F n) (main F n) i j w≠true := by
    intro yes
    obtain ⟨v,t,f⟩ := walk_to_run (inputWalk_complete _ _ _ _ _ yes)
    rw [h.2 _ f] at t
    exact eq (t.idx tag)
  simp [single,eq,ne]

theorem no_return (f : Away F p) (h : Link F p i j w) : Away F w := by
  obtain ⟨u,v,a,b,e⟩ := h
  have : nonHand u := by
    cases u with
    | hand t => exact False.elim (f t a)
    | _ => trivial
  have g := e.noReturn this a.2.2
  intro t z
  rw [b.same z] at g
  exact g

theorem private_walk {U : Support n} (h : Walk (net F n) U i j p)
    (start : ∀ w, U w=true → Away F w) : Away F p := by
  induction h with
  | start e => exact start _ e
  | red _ g ih =>
    simp only [net,decide_eq_true_eq] at g
    exact no_return ih g
  | blue _ g ih =>
    simp only [net,decide_eq_true_eq] at g
    exact no_return ih g

theorem cannot_feed (g : InputWalk (net F n) (aux F w) i j p) : Away F p := by
  cases g with
  | red g =>
    apply private_walk g
    intro v h
    simp only [aux,decide_eq_true_eq] at h
    rw [h.2];exact h.1
  | blue g => exact private_walk g (by simp [aux,empty])

theorem private_hit (f : Away F w) : IsPoint (inputSet (net F n) (aux F w) 1 0) w := by
  intro p;simp [inputSet,aux,single,f]

end ILR.Joint.Direct
