import ILR.Bounds.SerialSound

namespace ILR.Joint.Serial
open Bridge
variable {n L i j k a b r s t N : Nat} {p q w : Fin n} {C : Plan n}
  {u v : Place n} {f g : Phase}

def Only (C : Plan n) (L i j : Nat) (u : Place n) :=
  Path C L i j u ∧ ∀ v, Path C L i j v → v=u

theorem zero_walk (h : Walk C.G (single w) 0 0 p) : p=w := by
  cases h with
  | start e => simpa [single] using e

theorem Base.min (h : Base C i j p) : 0<j ∧ 8≤i+j ∧ (i=0 → 12≤j) := by
  cases h with
  | main v => have := positive v;omega
  | aux _ _ => unfold addr;omega
  | ghost => omega

theorem Base.eight (h : Base C i j p) (e : i+j<12) :
    i=2 ∧ j=6 ∧ p=C.h := by
  cases h with
  | main v => have := positive v;omega
  | aux _ _ => unfold addr at e;have := p.isLt;omega
  | ghost => exact ⟨rfl,rfl,rfl⟩

theorem aux_equal {x y : Nat} (h : Base C x y q)
    (eq : addr p + f.r = x+g.r) (eq' : 1+f.s = y+g.s) :
    p=q ∧ f=g := by
  have := f.small
  have := g.small
  cases h with
  | main _ | ghost => omega
  | @aux w q i j hw hwq =>
    unfold addr at eq
    have e : w=p := Fin.ext (by omega)
    have pa := phases (i:=0) (j:=0) (a:=i) (b:=j) (f:=f) (g:=g)
      (by omega) (by omega)
    obtain ⟨rfl,rfl,rfl⟩ := pa
    exact ⟨e.symm.trans (zero_walk (C:=C) hwq).symm,rfl⟩

theorem no_aux (f : Phase) (a b i j : Nat) (p : Fin n)
    (e : 2*a=addr p+2*i+f.r) (g : 8+2*a+4*b=1+2*i+4*j+f.s) :
    False := by
  unfold addr at e
  cases f <;> simp only [Phase.r,Phase.s] at e g <;> omega

/-- Early core phases need no congruence argument against the addresses;
the late hard target uses the even-even anchor and the forbidden residue. -/
theorem main_equal {x y : Nat} (h : Base C x y q)
    (eq : 2*i + f.r = x+g.r) (eq' : 8+2*i+4*j+f.s = y+g.s)
    (point : IsPoint (inputSet C.G C.I i j) p) (late : i+j≤n ∨ f=.root) :
    p=q ∧ f=g := by
  have z := f.small
  have zz := g.small
  have a := positive (C:=C) (inputWalk_complete _ _ _ _ _ point.hit)
  cases h with
  | ghost => omega
  | @aux w q i j _ _ =>
    rcases late with h|rfl
    · unfold addr at eq;omega
    exact False.elim (no_aux g _ _ _ _ w eq eq')
  | @main a b q he =>
    obtain ⟨e,u,v⟩ := phases (f:=f) (g:=g) (i:=i) (j:=j) (a:=a) (b:=b) eq (by omega)
    subst a;subst b
    have d := inputWalk_sound _ _ he
    rw [point q] at d
    exact ⟨(show q=p by simpa [single] using d).symm,v⟩

theorem early_only (h : IsPoint (inputSet C.G C.I i j) p)
    (late : i+j≤n ∨ f=.root) :
    Only C L (2*i+f.r) (8+2*i+4*j+f.s) (.stage p f) := by
  have hw := inputWalk_complete _ _ _ _ _ h.hit
  have := positive (C:=C) hw
  refine ⟨partial_path (main_path hw) f,?_⟩
  intro v path
  have shape := path.shape
  cases v with
  | stem | pad | code => simp only [Form] at shape;omega
  | stage q g =>
    obtain ⟨x,y,b,e,e',_⟩ := shape
    obtain ⟨rfl,rfl⟩ := main_equal b e e' h late
    rfl

theorem ghost_only (C : Plan n) (L : Nat) (hf : f≠.root) :
    Only C L (2+f.r) (6+f.s) (.stage C.h f) := by
  have z := f.small
  have h : 0<f.s := by cases f <;> simp_all [Phase.s]
  refine ⟨ghost_path C L hf,?_⟩
  intro v path
  have shape := path.shape
  cases v with
  | stem | pad | code => simp only [Form] at shape;omega
  | stage q g =>
    obtain ⟨x,y,b,e,e',_⟩ := shape
    obtain ⟨rfl,rfl,rfl⟩ := b.eight (by omega)
    have eq := phases (i:=0) (j:=0) (a:=0) (b:=0) (f:=f) (g:=g) (by omega) (by omega)
    rw [eq.2.2]

theorem aux_only (h : C.away p) (room : 6*n+5≤L) (f : Phase) :
    Only C L (addr p+f.r) (1+f.s) (.stage p f) := by
  have hit := (code_path C (by unfold addr;omega : 0<addr p) (addr_room room p)).last (.marker h)
  have a : 9≤addr p := by unfold addr;omega
  refine ⟨partial_path hit f,?_⟩
  intro v path
  have shape := path.shape
  cases v with
  | stem | pad | code => simp only [Form] at shape;omega
  | stage q g =>
    obtain ⟨x,y,b,e,e',_⟩ := shape
    obtain ⟨rfl,rfl⟩ := aux_equal b e e'
    rfl

end ILR.Joint.Serial
