import ILR.Bounds.Serialize

namespace ILR.Joint.Serial
open Bridge
variable {n L i j k a b r s t N : Nat} {p q w : Fin n} {C : Plan n}
  {u v : Node} {f g : Phase}
variable {D : Machine} {z : Fin n}

/-- There is only the blue lap out of the hard hand. -/
theorem lap_only (h : Move D (.hand D.M) i j u) :
    i=0 ∧ j=1 ∧ u=.hand 1 := by
  generalize ex : Node.hand D.M=w at h
  cases h with
  | time f e _ _ => cases ex;omega
  | @shade t _ _ _ _ _ | @feed t _ _ _ _ _ => unfold prev at ex;split at ex <;> cases ex
  | _ => cases ex;try exact ⟨rfl,rfl,rfl⟩

theorem red_only (h : Move D .source 1 0 u) : u=.hand 1 := by
  generalize ex : Node.source=w at h
  generalize i1 : (1:Nat)=i at h
  generalize j0 : (0:Nat)=j at h
  cases h with
  | @shade t _ _ _ _ e =>
    have := D.pos'
    unfold prev at ex
    split at ex
    · subst t;unfold Machine.maskRed at e;omega
    cases ex
  | @feed t _ _ _ _ e =>
    have := D.pos'
    unfold prev at ex
    split at ex
    · subst t;unfold Machine.feedRed Machine.V at e;omega
    cases ex
  | _ => cases ex;try rfl

theorem hard_blue (tag : Tag D (.hand D.M) z) :
    (Bridge.net D n).blue z p = true ↔ (main D n).red p = true := by
  simp only [Bridge.net,main,decide_eq_true_eq]
  constructor
  · rintro ⟨u,v,a,b,h⟩
    rw [a.same tag] at h
    rw [(lap_only h).2.2] at b
    exact ⟨_,b,.start⟩
  rintro ⟨u,f,e⟩
  rw [red_only e] at f
  exact ⟨_,_,tag,f,.lap⟩

theorem hard_red (tag : Tag D (.hand D.M) z) : (Bridge.net D n).red z p ≠ true := by
  intro e
  simp only [Bridge.net,decide_eq_true_eq] at e
  obtain ⟨u,v,a,b,h⟩ := e
  rw [a.same tag] at h
  cases (lap_only h).1

theorem clock_fits (room : D.book.length≤n) : D.M≤n := by
  simp only [Machine.book,chain,List.length_append,List.length_map,List.length_range] at room
  omega

theorem fast (room : D.book.length≤n) (tag : Tag D (.hand D.M) z)
    (a : ¬Away D p) (e : p≠z) :
    ∃ i j, i+j≤n ∧ IsPoint (inputSet (Bridge.net D n) (main D n) i j) p := by
  have : ∃ t, Tag D (.hand t) p :=
    Classical.byContradiction fun f => a (fun k g => f ⟨k,g⟩)
  obtain ⟨t,g⟩ := this
  obtain ⟨u,v⟩ := hand_range g
  have ne : t ≠ D.M := fun f => e ((f ▸ g : Tag D (.hand D.M) p).idx tag)
  have sum : D.R 0 t+D.S 0 t=t := by simp [D.length]
  have := clock_fits room
  exact ⟨_,_,by rw [sum];omega,(main_iff room g).mpr (hand_unique D u (by omega))⟩

noncomputable def ofClock (room : D.book.length≤n) (tag : Tag D (.hand D.M) z) : Plan n where
  G := Bridge.net D n
  I := main D n
  h := z
  away := Away D
  closed w p i j e h := private_walk h (by
    intro v g
    have : v=w := by simpa [single] using g
    rwa [this])
  safe e := e D.M tag
  red _ := hard_red tag
  blue _ := hard_blue tag
  early _ := fast room tag

theorem one_graph (room : D.book.length≤n) (enough : 11*n+18≤N) :
    ∃ (G : Graph N) (U : Inputs N 1), LocallyReachable G U ∧
      ∀ t, IsReachableIn G U t → 8+4*D.size≤t := by
  obtain ⟨p,tag⟩ := tag_of room
    (Run.mem (hand_run D 0 (by have := D.large;omega : 0<D.M) (Nat.le_refl _)) (by simp)) (by simp)
  let P := ofClock room tag
  let L := N-(5*n+13)
  obtain ⟨a,b,_,u,h⟩ := hand_witness D (by have := D.large;omega : 0<D.M) (Nat.le_refl _)
  have v := Bridge.first h
  have init : IsPoint (inputSet P.G P.I a b) P.h := (main_iff room tag).mpr h
  have begin : ∀ i j, IsPoint (inputSet P.G P.I i j) P.h → a+b≤i+j := by
    intro i j s
    exact Nat.le_trans u (Bridge.first ((main_iff room tag).mp s))
  obtain ⟨t,g⟩ := serialize P (L:=L) (N:=N) (by unfold L;omega) (by unfold L;omega) init begin
  exact ⟨_,_,⟨_,t⟩,fun m f => by have := g m f;omega⟩

end ILR.Joint.Serial
