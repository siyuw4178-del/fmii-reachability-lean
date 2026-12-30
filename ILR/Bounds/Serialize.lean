import ILR.Bounds.SerialSpace

namespace ILR.Joint.Serial
open Bridge
variable {n L i j k a b r s t N : Nat} {p q w : Fin n} {C : Plan n}
  {u v : Place n} {f g : Phase}
variable {z y : Fin N}

theorem edge (h : Link C L z i j y) : Edge (net C L N) z y i j := by
  obtain ⟨u,v,f,g,e⟩ := h
  have := e.len
  rcases (show i=1 ∧ j=0 ∨ i=0 ∧ j=1 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .red (by simp only [net,decide_eq_true_eq];exact ⟨u,v,f,g,e⟩)
  exact .blue (by simp only [net,decide_eq_true_eq];exact ⟨u,v,f,g,e⟩)

theorem start_walk (h : Enter C L i j z) : InputWalk (net C L N) (port C L N) i j z := by
  obtain ⟨u,f,e⟩ := h
  have := e.len
  rcases (show i=1 ∧ j=0 ∨ i=0 ∧ j=1 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .red (.start (by simp only [port,decide_eq_true_eq];exact ⟨u,f,e⟩))
  exact .blue (.start (by simp only [port,decide_eq_true_eq];exact ⟨u,f,e⟩))

theorem to_walk (eq : N=5*n+13+L) (h : Path C L i j u) (e : Print L u z) :
    InputWalk (net C L N) (port C L N) i j z := by
  induction h generalizing z with
  | start => have := e.1;simp [Legal] at this
  | @last i j a b u v f g ih =>
    rcases f.good with rfl|hg
    · obtain ⟨rfl,rfl⟩ := f.zero
      simpa using start_walk (C:=C) (L:=L) (i:=a) (j:=b) (z:=z) ⟨v,e,g⟩
    obtain ⟨w,tw⟩ := locate eq hg
    exact append_edge (ih tw) (edge ⟨u,v,tw,e,g⟩)

theorem unroll {U : Support N} (h : Walk (net C L N) U i j z)
    (start : ∀ w, U w=true → Enter C L a b w) :
    ∃ u, Print L u z ∧ Path C L (i+a) (j+b) u := by
  induction h with
  | start e =>
    obtain ⟨u,f,g⟩ := start _ e
    exact ⟨u,f,.last .start g⟩
  | red _ g ih =>
    simp only [net,decide_eq_true_eq] at g
    obtain ⟨u,f,z⟩ := ih
    obtain ⟨u',v,a,b,e⟩ := g
    rw [Print.unique a f] at e
    rw [Nat.add_right_comm _ 1]
    exact ⟨v,b,z.last e⟩
  | blue _ g ih =>
    simp only [net,decide_eq_true_eq] at g
    obtain ⟨u,f,z⟩ := ih
    obtain ⟨u',v,a,b,e⟩ := g
    rw [Print.unique a f] at e
    rw [Nat.add_right_comm _ 1]
    exact ⟨v,b,z.last e⟩

theorem to_path (g : InputWalk (net C L N) (port C L N) i j z) :
    ∃ u, Print L u z ∧ Path C L i j u := by
  cases g with
  | red g => exact unroll (a:=1) (b:=0) g (by simp [port])
  | blue g => exact unroll (a:=0) (b:=1) g (by simp [port])

theorem only_iff (eq : N=5*n+13+L) (tag : Print L u z) :
    IsPoint (inputSet (net C L N) (port C L N) i j) z ↔ Only C L i j u := by
  constructor
  · intro h
    obtain ⟨u',a,g⟩ := to_path (inputWalk_complete _ _ _ _ _ h.hit)
    rw [a.unique tag] at g
    refine ⟨g,?_⟩
    intro v f
    rcases f.good with rfl|hg
    · obtain ⟨rfl,rfl⟩ := f.zero
      have m := h.hit
      simp [inputSet,empty] at m
    obtain ⟨w,tw⟩ := locate eq hg
    have h' := inputWalk_sound _ _ (to_walk eq f tw)
    rw [h w] at h'
    have : w=z := by simpa [single] using h'
    subst w;exact tw.unique tag
  intro h w
  by_cases e : w=z
  · subst w
    simpa [single] using inputWalk_sound _ _ (to_walk eq h.1 tag)
  have ne : inputSet (net C L N) (port C L N) i j w≠true := by
    intro yes
    obtain ⟨v,t,f⟩ := to_path (inputWalk_complete _ _ _ _ _ yes)
    rw [h.2 _ f] at t
    exact e (t.sub tag)
  simp [single,e,ne]

theorem serialize (C : Plan n) (room : 6*n+5≤L) (eq : N=5*n+13+L)
    (target : IsPoint (inputSet C.G C.I a b) C.h)
    (first : ∀ i j, IsPoint (inputSet C.G C.I i j) C.h → a+b≤i+j) :
    IsReachableIn (net C L N) (inputs C L N) (limit L (a+b)) ∧
    ∀ m, IsReachableIn (net C L N) (inputs C L N) m → 8+4*(a+b)≤m := by
  constructor
  · refine ⟨by unfold limit;omega,?_⟩
    intro p
    obtain ⟨u,f⟩ := decode eq p
    obtain ⟨i,j,h,l,e⟩ := reach_all room target f.1
    exact ⟨0,⟨i,by omega⟩,⟨j,by omega⟩,h,l,(only_iff eq f).mpr e⟩
  intro m z
  obtain ⟨p,hp⟩ := locate eq (show Legal L (.stage C.h .root) from trivial)
  obtain ⟨r,i,j,_,l,h⟩ := z.2 p
  change IsPoint (inputSet (net C L N) (port C L N) _ _) p at h
  obtain ⟨a',b',w,u,v⟩ := old_target ((only_iff eq hp).mp h)
  have := first a' b' w
  omega

end ILR.Joint.Serial
