import ILR.Bounds.ThinIndex

namespace ILR.Shield
variable {n i j m : Nat} {G : Graph n} {s b w p : Fin n}
  {main : InputSupport n}
open Classical

/-- The target has no incoming blue edge.  The blocker is distinct from
    it and supports both loops; it must be invisible to the main witness. -/
structure Protect (G : Graph n) (s b : Fin n) : Prop where
  red : G.red b b = true
  blue : G.blue b b = true
  diff : b≠s
  noBlue : ∀ w, G.blue w s ≠ true

def aux (s b w : Fin n) : InputSupport n where
  red := single b
  blue := if w=s then empty else single w

def ports (main : InputSupport n) (s b : Fin n) : Inputs n (n+1) :=
  Fin.cases main (aux s b)

theorem loop (h : Protect G s b) (i j : Nat) : Walk G (single b) i j b := by
  induction j with
  | succ j ih => exact .blue ih h.blue
  | zero =>
    induction i with
    | succ i ih => exact .red ih h.red
    | zero => exact .start (by simp [single])

theorem reject (h : Protect G s b) (g : Walk G (aux s b w).blue i j p) (e : i=0) : p≠s := by
  intro eq
  subst p
  cases g with
  | start hit => by_cases he : w=s <;> simp [aux,single,empty,he] at hit;exact he hit.symm
  | red => omega
  | blue _ g => exact h.noBlue _ g

theorem not_single (h : Protect G s b)
    (g : IsPoint (inputSet G (aux s b w) i j) s) : False := by
  by_cases e : i=0
  · obtain f := inputWalk_complete _ _ _ _ _ g.hit
    cases f with
    | red => omega
    | blue f => exact reject h f e rfl
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero e
  have f : InputWalk G (aux s b w) (a+1) j b := .red (loop h a j)
  have q := inputWalk_sound _ _ f
  rw [g b] at q
  simp [single,h.diff] at q

theorem witness (G : Graph n) (s b w : Fin n) (e : w≠s) :
    IsPoint (inputSet G (aux s b w) 0 1) w := by
  intro p;simp [aux,inputSet,e]

/-- Every other state is available at cost one.  At the chosen state the
    main channel is exactly as restrictive as before adding the ports. -/
theorem lift_iff (h : Protect G s b) (main : InputSupport n) (m : Nat) :
    IsReachableIn G (ports main s b) m ↔
      ∃ i j : Nat, 0<i+j ∧ i+j≤m ∧ IsPoint (inputSet G main i j) s := by
  constructor
  · intro r
    obtain ⟨c,i,j,p,l,hc⟩ := r.2 s
    cases c using Fin.cases with
    | zero =>
      simp only [ports,Fin.cases_zero] at hc
      exact ⟨_,_,p,l,hc⟩
    | succ t =>
      simp only [ports,Fin.cases_succ] at hc
      exact False.elim (not_single h hc)
  rintro ⟨i,j,p,l,q⟩
  refine ⟨by omega,?_⟩
  intro w
  by_cases e : w=s
  · subst w
    refine ⟨0,⟨i,by omega⟩,⟨j,by omega⟩,by dsimp;omega,by dsimp;omega,?_⟩
    simpa only [ports,Fin.cases_zero] using q
  refine ⟨w.succ,⟨0,by omega⟩,⟨1,by omega⟩,by dsimp;omega,by dsimp;omega,?_⟩
  simpa only [ports,Fin.cases_succ] using witness G s b w e

end ILR.Shield
