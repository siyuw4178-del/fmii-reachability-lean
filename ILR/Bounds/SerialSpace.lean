import ILR.Bounds.SerialTarget

namespace ILR.Joint.Serial
open Bridge
variable {n L i j k a b r s t N : Nat} {p q w : Fin n} {C : Plan n}
  {u v : Place n} {f g : Phase}
variable {z y : Fin N}

/-- One-based addresses on exactly 5n+13+L states; stem zero is the input. -/
def label : Place n → Nat
  | .stem t => t
  | .pad t => 11+t
  | .stage p f => 14+5*p.val+f.k
  | .code t => 13+5*n+t

def Print (L : Nat) (u : Place n) (z : Fin N) := Legal L u ∧ z.val+1=label u

theorem inj_phase (h : f.k=g.k) : f=g := by
  cases f <;> cases g <;> simp_all [Phase.k]

theorem unique_stage (h : 14+5*p.val+f.k=14+5*q.val+g.k) :
    Place.stage p f=.stage q g := by
  have := f.small
  have := g.small
  have e : p=q := Fin.ext (by omega)
  have w : f=g := inj_phase (by omega)
  rw [e,w]

theorem Print.unique (h : Print L u z) (g : Print L v z) : u=v := by
  cases u <;> cases v <;> simp only [Print,Legal,label] at h g
  all_goals try first | congr 1 <;> omega | omega
  all_goals try apply unique_stage;omega
  all_goals first
    | rename_i p f t;have := Phase.small f;have := p.isLt;omega
    | rename_i t p f;have := Phase.small f;have := p.isLt;omega

theorem Print.sub (h : Print L u z) (g : Print L u y) : z=y :=
  Fin.ext (by have := h.2;have := g.2;omega)

theorem locate (e : N=5*n+13+L) (h : Legal L u) : ∃ z : Fin N, Print L u z := by
  have v : 0<label u ∧ label u≤N := by
    cases u with
    | stage p f => have := f.small;have := p.isLt;simp only [label];omega
    | stem | pad | code => simp only [Legal,label] at h ⊢;omega
  exact ⟨⟨label u-1,by omega⟩,h,by simp only;omega⟩

theorem slots (t : Nat) (b : t<5) : ∃ f : Phase, t=f.k := by
  rcases (show t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 by omega) with rfl|rfl|rfl|rfl|rfl
  · exact ⟨.root,rfl⟩
  · exact ⟨.B,rfl⟩
  · exact ⟨.BB,rfl⟩
  · exact ⟨.BBB,rfl⟩
  · exact ⟨.BBR,rfl⟩

theorem decode (e : N=5*n+13+L) (z : Fin N) : ∃ u : Place n, Print L u z := by
  by_cases h : z.val<11
  · exact ⟨.stem (z.val+1),⟨by omega,by omega⟩,rfl⟩
  by_cases b : z.val<13
  · exact ⟨.pad (z.val-10),⟨by omega,by omega⟩,by simp only [label];omega⟩
  by_cases v : z.val<13+5*n
  · obtain ⟨f,t⟩ := slots ((z.val-13)%5) (by omega)
    let p : Fin n := ⟨(z.val-13)/5,by omega⟩
    exact ⟨.stage p f,trivial,by simp only [label,p];omega⟩
  exact ⟨.code (z.val-(12+5*n)),⟨by omega,by omega⟩,by simp only [label];omega⟩

theorem Arc.len (h : Arc C L u i j v) : i+j=1 := by cases h <;> rfl

theorem Arc.good (h : Arc C L u i j v) : Legal L v := by
  cases h <;> simp only [Legal] <;> first | trivial | omega

theorem Path.good (h : Path C L i j v) : v=.stem 0 ∨ Legal L v := by
  cases h with
  | start => exact .inl rfl
  | last _ e => exact .inr e.good

theorem Path.zero (h : Path C L i j (.stem 0)) : i=0 ∧ j=0 := h.shape.2

open Classical

def Link (C : Plan n) (L : Nat) (z : Fin N) (i j : Nat) (y : Fin N) :=
  ∃ u v, Print L u z ∧ Print L v y ∧ Arc C L u i j v

def Enter (C : Plan n) (L i j : Nat) (z : Fin N) :=
  ∃ v, Print L v z ∧ Arc C L (.stem 0) i j v

noncomputable def net (C : Plan n) (L N : Nat) : Graph N where
  red p w := decide (Link C L p 1 0 w)
  blue p w := decide (Link C L p 0 1 w)

noncomputable def port (C : Plan n) (L N : Nat) : InputSupport N where
  red w := decide (Enter C L 1 0 w)
  blue w := decide (Enter C L 0 1 w)

noncomputable def inputs (C : Plan n) (L N : Nat) : Inputs N 1 := fun _ => port C L N

end ILR.Joint.Serial
