import ILR.Bounds.Serial

namespace ILR.Joint.Serial
open Bridge
variable {n L i j k a b r s t N : Nat} {p q w : Fin n} {C : Plan n}
  {u v : Place n} {f g : Phase}

def Form (C : Plan n) (L i j : Nat) : Place n → Prop
  | .stem t => t≤11 ∧ i=0 ∧ j=t
  | .code t => 0<t ∧ t≤L ∧ i=t ∧ j=0
  | .pad t => 0<t ∧ t≤2 ∧ i=t ∧ j=6
  | .stage p f => ∃ x y, Base C x y p ∧ i=x+f.r ∧ j=y+f.s ∧ (f=.root → 8<x+y)

theorem Base.lower (h : Base C i j p) : 8≤i+j := by
  cases h with
  | main v => have := positive v;omega
  | aux _ _ => unfold addr;omega
  | ghost => decide

theorem Path.shape (h : Path C L i j u) : Form C L i j u := by
  induction h with
  | start => exact ⟨by decide,rfl,rfl⟩
  | @last i j a b u v hw e ih =>
    cases e with
    | stem | codeStart | code | pad1 | pad2 =>
      simp only [Form] at ih ⊢
      omega
    | initial =>
      obtain ⟨_,_,rfl,rfl⟩ := ih
      exact ⟨_,_,.ghost,rfl,rfl,by simp⟩
    | inject g =>
      obtain ⟨_,rfl,rfl⟩ := ih
      exact ⟨_,_,.main (i:=0) (j:=1) (.blue (.start g)),rfl,rfl,by decide⟩
    | marker g =>
      obtain ⟨_,_,rfl,rfl⟩ := ih
      exact ⟨_,_,.aux g (.start (by simp [single])),rfl,rfl,by unfold addr;omega⟩
    | B | BB | BBB | BBR =>
      obtain ⟨x,y,h,rfl,rfl,_⟩ := ih
      exact ⟨_,_,h,rfl,rfl,by simp⟩
    | R g =>
      obtain ⟨x,y,h,rfl,rfl,_⟩ := ih
      exact ⟨_,_,h.red g,rfl,rfl,by have := h.lower;omega⟩
    | U g =>
      obtain ⟨x,y,h,rfl,rfl,_⟩ := ih
      exact ⟨_,_,h.blue g,rfl,rfl,by have := h.lower;omega⟩

theorem stem_path (C : Plan n) (L : Nat) (le : t≤11) : Path C L 0 t (.stem t) := by
  induction t with
  | zero => exact .start
  | succ t ih => exact (ih (by omega)).last (.stem le)

theorem code_path (C : Plan n) (h : 0<t) (le : t≤L) : Path C L t 0 (.code t) := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases z : t=0
    · subst t;exact .last .start (.codeStart le)
    exact (ih (by omega) (by omega)).last (.code (by omega) le)

theorem pad_path (C : Plan n) (L : Nat) : Path C L 2 6 (.pad 2) :=
  ((stem_path C L (by decide : 6≤11)).last .pad1).last .pad2

theorem advance {U : Support n}
    (h : Walk C.G U i j p)
    (z : ∀ p, U p=true → Path C L a b (.stage p .root)) :
    Path C L (a+2*i) (b+2*i+4*j) (.stage p .root) := by
  induction h with
  | start g => simpa using z _ g
  | @red i j p q _ g ih =>
    have v := (((ih.last .B).last .BB).last .BBR).last (.R g)
    rw [show a+2*(i+1) = a+2*i+0+0+1+1 by omega,
      show b+2*(i+1)+4*j=b+2*i+4*j+1+1+0+0 by omega]
    exact v
  | @blue i j p q _ g ih =>
    have v := (((ih.last .B).last .BB).last .BBB).last (.U g)
    rw [show b+2*i+4*(j+1)=b+2*i+4*j+1+1+1+1 by omega]
    exact v

theorem main_path (h : InputWalk C.G C.I i j p) :
    Path C L (2*i) (8+2*i+4*j) (.stage p .root) := by
  cases h with
  | @red i j p g =>
    have w := advance (C:=C) (L:=L) (a:=2) (b:=10) g (by
      intro p u
      exact ((((pad_path C L).last .initial).last .BB).last .BBB).last (.U ((C.blue p).mpr u)))
    rwa [show 2*(i+1)=2+2*i by omega,show 8+(2+2*i)=10+2*i by omega]
  | @blue i j p g =>
    have w := advance (C:=C) (L:=L) (a:=0) (b:=12) g (by
      intro p u
      exact (stem_path C L (by decide : 11≤11)).last (.inject u))
    rwa [Nat.zero_add,show 12+2*i+4*j=8+2*i+4*(j+1) by omega] at w

theorem partial_path (v : Path C L i j (.stage p .root)) (f : Phase) :
    Path C L (i+f.r) (j+f.s) (.stage p f) := by
  cases f with
  | root => exact v
  | B => exact v.last .B
  | BB => exact (v.last .B).last .BB
  | BBB => exact ((v.last .B).last .BB).last .BBB
  | BBR => exact ((v.last .B).last .BB).last .BBR

theorem ghost_path (C : Plan n) (L : Nat) (hf : f≠.root) :
    Path C L (2+f.r) (6+f.s) (.stage C.h f) := by
  have v := (pad_path C L).last .initial
  cases f with
  | root => contradiction
  | B => exact v
  | BB => exact v.last .BB
  | BBB => exact (v.last .BB).last .BBB
  | BBR => exact (v.last .BB).last .BBR

end ILR.Joint.Serial
