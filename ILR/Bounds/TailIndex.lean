import ILR.Bounds.TailPaths

namespace ILR.Joint.Tail.Thin
open Free Spectrum
open Direct (flat_size)
open Bridge (Slot red blue shade_len front front_zero color_step mstep lcmList list_spec list_pos aligned_prefix slots slots_len)
variable {a b c d i j k l n m x y r s t p z Y : Nat} {A B : Row} {L : List Nat}

variable {F : Rig} {u v : Node} {q : Slot} {e : Bool}


def gates (F : Rig) := (List.range F.k).flatMap fun z =>
  (List.range F.k).map (Node.gate (z+1))

def book (F : Rig) :=
  (List.range F.M).map (fun t => Node.hand (t+1)) ++
  (F.pool.map Node.loc ++ (gates F ++ [.dead,.block]))

theorem gates_size (F : Rig) : (gates F).length=F.k*F.k := by
  unfold gates
  rw [flat_size _ _ (m:=F.k) (by simp),List.length_range]

theorem book_size (F : Rig) : (book F).length = F.W+F.M+(F.k*F.k+2) := by
  simp only [book,List.length_append,List.length_map,List.length_range,
    Rig.pool,slots_len,List.length_cons,List.length_nil,gates_size,Rig.W]
  omega

theorem Run.mem (h : Run F i j u) (nz : u≠.source) : u∈book F := by
  have f := h.sound
  simp only [book,List.mem_append]
  cases u with
  | source => contradiction
  | hand t =>
    have := f.1
    have := f.2.1
    exact .inl (List.mem_map.mpr ⟨t-1,List.mem_range.mpr (by omega),by congr 1;omega⟩)
  | dead | block => simp
  | loc s =>
    obtain ⟨_,w,_⟩ := f
    exact .inr (.inl (List.mem_map.mpr ⟨s,w.mem,rfl⟩))
  | gate z l =>
    obtain ⟨hp,ub,_,p,_,rfl⟩ := f
    obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
    exact .inr (.inr (.inl (List.mem_flatMap.mpr ⟨q,List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨_,List.mem_range.mpr (Nat.lt_of_lt_of_le (Nat.mod_lt p hp) ub),rfl⟩⟩)))

variable {w p : Fin n}
open Classical


/-- A repeated vector does not create unbudgeted vertices: use the first
    occurrence. Unused indices become isolated vertices with private inputs. -/
def Index (F : Rig) (u : Node) (p : Fin n) : Prop :=
  (book F)[p.val]?=some u ∧ p.val=(book F).idxOf u ∧ u≠.source

theorem roundtrip (L : List Node) (h : u∈L) : L[L.idxOf u]?=some u := by
  induction L with
  | nil => contradiction
  | cons t L ih =>
    by_cases ht : t=u
    · subst t;simp
    simp only [List.idxOf_cons,beq_eq_false_iff_ne.mpr ht,cond_false,List.getElem?_cons_succ]
    exact ih ((List.mem_cons.mp h).resolve_left (Ne.symm ht))

theorem tag_of (room : (book F).length≤n) (h : u∈(book F)) (nz : u≠.source) :
    ∃ p : Fin n, Index F u p :=
  ⟨⟨(book F).idxOf u,Nat.lt_of_lt_of_le (List.idxOf_lt_length h) room⟩,roundtrip (book F) h,rfl,nz⟩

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

theorem run_to_walk (room : (book F).length≤n) (h : Run F i j u) (e : Index F u p) :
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

theorem main_iff (room : (book F).length≤n) (tag : Index F u p) :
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


end ILR.Joint.Tail.Thin
