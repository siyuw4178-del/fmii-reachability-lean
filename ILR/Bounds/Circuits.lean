import ILR.Bounds.PaidCombo

namespace ILR.Joint
variable {n t P i j x y : Nat} {G : Graph n} {u v w z : Fin n} {L S : List (Fin n)}

def Path (G : Graph n) (u v : Fin n) := ∃ p q, Walk G (single u) p q v

theorem Path.refl (G : Graph n) (u : Fin n) : Path G u u := ⟨0,0,self _ _⟩

theorem Path.trans (f : Path G u v) (g : Path G v w) : Path G u w := by
  obtain ⟨_,_,e⟩ := f
  obtain ⟨_,_,h⟩ := g
  exact ⟨_,_,join e h⟩

/-- Every set of vertices in one SCC has at most t elements. -/
def SCCBound (G : Graph n) (t : Nat) :=
  ∀ (u : Fin n) (L : List (Fin n)), L.Nodup →
    (∀ v∈L, Path G u v ∧ Path G v u) → L.length≤t

/-- Simple return to the initial vertex. Self-loops are allowed. -/
def Circuit (G : Graph n) (u : Fin n) (x y : Nat) :=
  ∃ p q i j v L, Trace G u p q v L ∧ L.Nodup ∧ Edge G v u i j ∧ x=p+i ∧ y=q+j

theorem Trace.both (f : Trace G u x y v L) (nd : L.Nodup) (wL : w∈L) :
    ∃ p q a b K M, Trace G u p q w K ∧ K.Nodup ∧ K ⊆ L ∧
      Trace G w a b v M ∧ M.Nodup ∧ M ⊆ L ∧ x=p+a ∧ y=q+b := by
  induction f with
  | start =>
    have : w=u := by simpa using wL
    subst w
    exact ⟨0,0,0,0,_,_,.start,nd,fun _ h => h,.start,nd,fun _ h => h,rfl,rfl⟩
  | @step x y v t L i j z e ih =>
    rcases List.mem_cons.mp wL with eq|mem
    · subst w
      exact ⟨_,_,0,0,_,_,z.step e,nd,fun _ h => h,.start,by simp,by simp,rfl,rfl⟩
    obtain ⟨p,q,a,b,K,M,h,nd',sub,g,m,mL,ux,uy⟩ := ih (List.nodup_cons.mp nd).2 mem
    have nM : t∉M := fun h => (List.nodup_cons.mp nd).1 (mL h)
    have sM : t::M ⊆ t::L := by
      intro z hz
      exact List.mem_cons.mpr ((List.mem_cons.mp hz).imp_right (fun h => mL h))
    exact ⟨_,_,_,_,_,_,h,nd',List.subset_cons_of_subset t sub,g.step e,
      List.nodup_cons.mpr ⟨nM,m⟩,sM,by omega,by omega⟩

theorem Trace.local_length (f : Trace G u x y v L) (nd : L.Nodup)
    (h : SCCBound G t) (back : ∀ z∈L, Path G z u) : x+y+1 ≤ t := by
  have l : L.length=x+y+1 := by
    clear nd back
    induction f with
    | start => rfl
    | step _ e ih => have := e.length; rw [List.length_cons]; omega
  rw [← l]
  apply h u L nd
  intro z hz
  obtain ⟨_,_,_,_,_,_,g,_⟩ := f.both nd hz
  exact ⟨⟨_,_,g.walk⟩,back z hz⟩

theorem Circuit.walk (h : Circuit G u x y) : Walk G (single u) x y u := by
  obtain ⟨_,_,_,_,_,_,f,_,e,rfl,rfl⟩ := h
  exact e.append f.walk

theorem Circuit.size (h : Circuit G u x y) (sc : SCCBound G t) : 0<x+y ∧ x+y≤t := by
  obtain ⟨_,_,_,_,_,_,f,nd,e,rfl,rfl⟩ := h
  have l := e.length
  have len := f.local_length nd sc (by
    intro w wh
    obtain ⟨_,_,_,_,_,_,_,_,_,g,_⟩ := f.both nd wh
    exact ⟨_,_,e.append g.walk⟩)
  omega

theorem all_scc (G : Graph n) : SCCBound G n := fun _ _ nd _ => size nd

def Chain (G : Graph n) (S : List (Fin n)) :=
  ∀ u∈S, ∀ v∈S, Path G u v ∨ Path G v u

def Cycles (G : Graph n) (S : List (Fin n)) (a b : Nat) :=
  ∃ u∈S, Circuit G u a b

theorem Cycles.length (c : Cycles G S x y) (sc : SCCBound G t) : 0<x+y ∧ x+y≤t := by
  obtain ⟨_,_,h⟩ := c
  exact h.size sc

theorem Cycles.to_loop (c : Cycles G S x y) : LoopAt G S x y := by
  obtain ⟨u,h,f⟩ := c
  obtain ⟨s,l⟩ := f.size (all_scc G)
  exact ⟨s,l,u,h,f.walk⟩

/-- Only pairs of cycles with comparable base states contribute.
    The divisibility conditions can be checked on simple cycles. -/
structure Modulus (G : Graph n) (P : Nat) : Prop where
  pos : 0<P
  one : ∀ u a b, Circuit G u a b → Nat.gcd a b ∣ P
  two : ∀ u v a b c d, Circuit G u a b → Circuit G v c d →
    (Path G u v ∨ Path G v u) → 0<det a b c d → PairMod P a b c d

theorem Modulus.pays (h : Modulus G P) (sub : Chain G S) : Pays (Cycles G S) P := by
  constructor
  · rintro a b ⟨u,_,g⟩
    exact h.one u a b g
  · rintro a b c d ⟨u,hu,g⟩ ⟨v,hv,f⟩ hp
    exact h.two u v a b c d g f (sub u hu v hv) hp

theorem coarse (sc : SCCBound G t) : Modulus G (period (t*t)) := by
  refine ⟨period_pos _,?_,?_⟩
  · intro u a b g
    obtain ⟨p,l⟩ := g.size sc
    have sq : t≤t*t := by simpa using Nat.mul_le_mul_left t (show 1≤t by omega)
    by_cases z : 0<a
    · exact Nat.dvd_trans (Nat.gcd_dvd_left _ _) (period_dvd z (by omega))
    · exact Nat.dvd_trans (Nat.gcd_dvd_right _ _) (period_dvd (by omega) (by omega))
  · intro u v a b c d g f _ pos
    exact PairMod.of_dvd (det_dvd (g.size sc).2 (f.size sc).2 pos)

end ILR.Joint
