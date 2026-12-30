import ILR.Bounds.SerialSingleton

namespace ILR.Joint.Serial
open Bridge
variable {n L i j k a b r s t N : Nat} {p q w : Fin n} {C : Plan n}
  {u v : Place n} {f g : Phase}

theorem stem_only (C : Plan n) (L : Nat) (le : t≤11) :
    Only C L 0 t (.stem t) := by
  refine ⟨stem_path C L le,?_⟩
  intro v path
  have shape := path.shape
  cases v with
  | stem => rw [shape.2.2]
  | pad | code => simp only [Form] at shape;omega
  | stage q g =>
    obtain ⟨x,y,b,e,e',_⟩ := shape
    have := b.min.2.2 (by omega)
    omega

theorem code_only (C : Plan n) (pos : 0<t) (le : t≤L) :
    Only C L t 0 (.code t) := by
  refine ⟨code_path C pos le,?_⟩
  intro v path
  have shape := path.shape
  cases v with
  | code => rw [shape.2.2.1]
  | pad | stem => simp only [Form] at shape;omega
  | stage q g =>
    obtain ⟨x,y,b,e,e',_⟩ := shape
    have := b.min;omega

theorem pad_only (C : Plan n) (L : Nat) (pos : 0<t) (le : t≤2) :
    Only C L t 6 (.pad t) := by
  refine ⟨?_,?_⟩
  · rcases (show t=1 ∨ t=2 by omega) with rfl|rfl
    · exact (stem_path C L (by decide : 6≤11)).last .pad1
    exact pad_path C L
  intro v path
  have shape := path.shape
  cases v with
  | pad => rw [shape.2.2.1]
  | code | stem => simp only [Form] at shape;omega
  | stage q g =>
    obtain ⟨x,y,b,e,e',h⟩ := shape
    have := b.lower
    have z : g=.root := by
      have f : g.s=0 := by omega
      cases g <;> simp_all [Phase.s]
    have := h z
    omega

/-- A singleton occurrence of the designated target necessarily comes from
    an unambiguous grid point of the original channel. In particular no
    address or partially executed pulse can produce an early target. -/
theorem old_target (h : Only C L i j (.stage C.h .root)) :
    ∃ a b, IsPoint (inputSet C.G C.I a b) C.h ∧ i=2*a ∧ j=8+2*a+4*b := by
  obtain ⟨x,y,b,e,d,g⟩ := h.1.shape
  cases b with
  | ghost => have := g rfl;omega
  | aux f w => exact False.elim (C.safe (C.closed _ _ _ _ f w))
  | @main a b _ z =>
    refine ⟨a,b,?_,e,d⟩
    intro v
    by_cases eq : v=C.h
    · subst v;simpa [single] using inputWalk_sound _ _ z
    have neq : inputSet C.G C.I a b v≠true := by
      intro w
      have u := main_path (C:=C) (L:=L) (inputWalk_complete _ _ _ _ _ w)
      simp only [Phase.r,Phase.s,Nat.add_zero] at e d
      rw [←d,←e] at u
      have := h.2 _ u
      cases this;contradiction
    simp [single,eq,neq]

def Legal (L : Nat) : Place n → Prop
  | .stem t => 0<t ∧ t≤11
  | .pad t => 0<t ∧ t≤2
  | .stage _ _ => True
  | .code t => 0<t ∧ t≤L

def limit (L t : Nat) := max (L+4) (8+4*t)

theorem reach_all (room : 6*n+5≤L) (hit : IsPoint (inputSet C.G C.I a b) C.h)
    (hu : Legal L u) : ∃ i j, 0<i+j ∧ i+j≤limit L (a+b) ∧ Only C L i j u := by
  have hn := C.h.isLt
  have low := positive (C:=C) (inputWalk_complete _ _ _ _ _ hit.hit)
  unfold limit
  cases u with
  | stem i =>
    obtain ⟨g,z⟩ := hu
    exact ⟨0,i,by omega,by omega,stem_only _ _ z⟩
  | pad i =>
    obtain ⟨g,z⟩ := hu
    exact ⟨i,6,by omega,by omega,pad_only _ _ g z⟩
  | code i =>
    obtain ⟨g,z⟩ := hu
    exact ⟨i,0,by omega,by omega,code_only _ g z⟩
  | stage p f =>
    have := f.small
    by_cases z : p=C.h
    · subst p
      by_cases b : f=.root
      · subst f
        refine ⟨_,_,?_,?_,early_only hit (.inr rfl)⟩ <;> simp only [Phase.r,Phase.s] <;> omega
      exact ⟨_,_,by omega,by omega,ghost_only C L b⟩
    by_cases d : C.away p
    · have := addr_room room p
      exact ⟨_,_,by omega,by omega,aux_only d room f⟩
    obtain ⟨i,j,g,h⟩ := C.early p d z
    exact ⟨_,_,by omega,by omega,early_only h (.inl g)⟩

end ILR.Joint.Serial
