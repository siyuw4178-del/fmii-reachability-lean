import ILR.Bounds.FareyRight
namespace ILR.Joint.Previsit.Reset
open Free Spectrum
open Bridge (Slot red blue shade_len mstep lcmList list_spec list_pos slots slots_len
  front front_zero front_bound aligned_prefix residual color_step front_step)
open Direct (addR addL scaleR scaleL)
variable {a b c d i j k l n m x y r s t p q z h Y : Nat} {A B : Row} {L : List Nat}

namespace Rig
variable {F : Rig} {u v : Node}

private def fill {α β : Type} (A : List α) (f : α → Nat) (g : α → Nat → β) :=
  A.flatMap fun p => (List.range (f p)).map (g p)

private theorem fill_mem {α β : Type} {x : β} {A : List α} {f : α → Nat} {g : α → Nat → β} :
    x∈fill A f g ↔ ∃ a∈A, ∃ i<f a, g a i=x := by
  simp [fill,List.mem_flatMap,List.mem_map]

private theorem fill_len {α β : Type} (A : List α) (f : α → Nat) (g : α → Nat → β) :
    (fill A f g).length=(A.map f).sum := by simp [fill,List.length_flatMap]

private theorem fill_nodup {α β : Type} {A : List α} {f : α → Nat} {g : α → Nat → β}
    (nd : A.Nodup) (inj : ∀ a b i j, g a i=g b j → a=b ∧ i=j) :
    (fill A f g).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro a _
    exact List.pairwise_map.mpr (List.Pairwise.imp
      (fun {i j} h e => h (inj a a i j e).2) List.nodup_range)
  apply List.Pairwise.imp _ nd
  intro a b ne u hu v hv eq
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hv
  exact ne (inj _ _ i j eq).1

def chainList (F : Rig) := (List.range F.L).map (fun i => Node.chain (i+1))
def bank (A : Row) (c : Nat → Nat → Nat → Node) :=
  fill A (fun p => p.1+p.2) (fun p => c p.1 p.2)
def book (F : Rig) := F.chainList ++ (bank F.A .left ++ bank F.B .right)
def size (F : Rig) := F.W+F.L

theorem book_size (F : Rig) : F.book.length=F.size := by
  simp only [book,List.length_append,chainList,List.length_map,List.length_range,
    bank,fill_len,size,W,mass]
  omega

def Real (F : Rig) : Node → Prop
  | .chain i => 0<i ∧ i≤F.L
  | .left a b i => (a,b)∈F.A ∧ i<a+b
  | .right c d j => (c,d)∈F.B ∧ j<c+d

private theorem bank_mem {c : Nat → Nat → Nat → Node} : u ∈ bank A c ↔
    ∃ a b, (a,b)∈A ∧ ∃ i<a+b, c a b i=u := by
  rw [bank,fill_mem]
  constructor
  · rintro ⟨⟨a,b⟩,w,i,l,z⟩
    exact ⟨a,b,w,i,l,z⟩
  rintro ⟨a,b,w,i,l,z⟩
  exact ⟨(a,b),w,i,l,z⟩

private theorem chain_mem : u∈F.chainList ↔ ∃ i<F.L, Node.chain (i+1)=u := by
  simp [chainList,List.mem_map]

theorem mem : u∈F.book ↔ F.Real u := by
  cases u <;> simp [book,Real,bank_mem,chain_mem]
  case chain i =>
    constructor
    · rintro ⟨v,a,b⟩;omega
    intro h;exact ⟨i-1,by omega,by omega⟩
  all_goals
    constructor
    · rintro ⟨_,_,h,_,l,rfl,rfl,rfl⟩;exact ⟨h,l⟩
    rintro ⟨h,l⟩;exact ⟨_,_,h,_,l,rfl,rfl,rfl⟩

theorem nodup (fa : F.A.Nodup) (fb : F.B.Nodup) : F.book.Nodup := by
  have ha : (bank F.A .left).Nodup := fill_nodup fa (by
    rintro ⟨a,b⟩ ⟨c,d⟩ i j e;cases e;exact ⟨rfl,rfl⟩)
  have hb : (bank F.B .right).Nodup := fill_nodup fb (by
    rintro ⟨a,b⟩ ⟨c,d⟩ i j e;cases e;exact ⟨rfl,rfl⟩)
  have hc : F.chainList.Nodup := List.pairwise_map.mpr
    (List.Pairwise.imp (fun h e => h (Nat.succ.inj (Node.chain.inj e))) List.nodup_range)
  unfold book
  refine List.pairwise_append.mpr ⟨hc,List.pairwise_append.mpr ⟨ha,hb,?_⟩,?_⟩
  all_goals
    intro x h y m e
    subst y
    cases x <;> simp [chain_mem,bank_mem] at h m

theorem addressed (h : u∈F.book) : F.Addressed u := by
  have a := mem.mp h
  cases u with
  | chain i => exact chain_alone a.1 a.2
  | left u v i => exact left_alone a.1 a.2
  | right u v i => exact right_alone a.1 a.2

theorem Run.mem (s : F.Run t r u) (h : 0<t) : u∈F.book := by
  have g := s.sound
  apply Rig.mem.mpr
  cases u with
  | chain i => obtain ⟨l,rfl,_⟩ := g;exact ⟨h,l⟩
  | left a b j =>
    obtain ⟨w,k,_,_,rfl⟩ := g
    exact ⟨w,Nat.mod_lt _ (lpos w)⟩
  | right c d j => exact ⟨g.1,g.2.1⟩

end Rig

namespace Rig
variable {F : Rig} {u v : Node} {w w' : Fin F.book.length}

private theorem same {J : List Node} (nd : J.Nodup) {p q : Fin J.length}
    (f : J.get p=J.get q) : p=q := by
  induction J with
  | nil => exact Fin.elim0 p
  | cons x J ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp nd
    rcases p with ⟨_|i,hi⟩ <;> rcases q with ⟨_|j,hj⟩
    · rfl
    · simp only [List.get_eq_getElem,List.getElem_cons_zero,List.getElem_cons_succ] at f
      exact False.elim (ne (by rw [f];exact J.get_mem ⟨j,by simpa using hj⟩))
    · simp only [List.get_eq_getElem,List.getElem_cons_zero,List.getElem_cons_succ] at f
      exact False.elim (ne (by rw [←f];exact J.get_mem ⟨i,by simpa using hi⟩))
    rw [List.get_cons_succ,List.get_cons_succ] at f
    have h := congrArg Fin.val (ih nd f)
    exact Fin.ext (congrArg Nat.succ h)

open Classical in
noncomputable def net (F : Rig) : Graph F.book.length where
  red p w := decide (F.Move (F.book.get p) 1 (F.book.get w))
  blue p w := decide (F.Move (F.book.get p) 0 (F.book.get w))

def pin (F : Rig) : InputSupport F.book.length where
  red w := decide (F.book.get w=.chain 1)
  blue := empty

def ports (F : Rig) : Inputs F.book.length 1 := fun _ => F.pin

def root (F : Rig) : Fin F.book.length :=
  ⟨0,by rw [book_size,size];have := F.length;omega⟩

theorem root_get (F : Rig) : F.book.get F.root=.chain 1 := by
  have h : 0<F.chainList.length := by simpa [chainList] using F.length
  rw [List.get_eq_getElem];unfold root book;rw [List.getElem_append_left h];simp [chainList]

theorem pin_exact (fa : F.A.Nodup) (fb : F.B.Nodup) :
    F.pin.red=single F.root ∧ F.pin.blue=empty := by
  refine ⟨funext fun w => ?_,rfl⟩
  by_cases h : w=F.root
  · subst w;simp [pin,single,root_get,-List.get_eq_getElem]
  have ne : F.book.get w≠.chain 1 := fun e => h (same (nodup fa fb) (e.trans F.root_get.symm))
  simp [pin,single,ne,h,-List.get_eq_getElem]

theorem source {i : Nat} (e : F.Move u i v) (eq : u=.chain 0) : i=1 ∧ v=.chain 1 := by
  cases e with
  | addr w => cases eq
  | start _ => have := F.length;simp at eq;omega
  | chain h => simp at eq;simp [eq]
  | _ => cases eq

theorem edge (e : F.Move (F.book.get w) i (F.book.get w')) :
    Edge F.net w w' i (1-i) := by
  have := e.unit
  rcases (show i=1 ∨ i=0 by omega) with rfl|rfl
  · exact .red (by simpa [net] using e)
  exact .blue (by simpa [net] using e)

theorem to_walk (g : F.Run t r u) (ht : 0<t) (idx : F.book.get w=u) :
    InputWalk F.net F.pin r (t-r) w := by
  induction g generalizing w with
  | start => omega
  | @step u v i t r f e ih =>
    by_cases h : t=0
    · subst t
      cases f
      obtain ⟨rfl,rfl⟩ := source e rfl
      exact .red (.start (by simpa [pin] using idx))
    obtain ⟨j,hj⟩ := List.get_of_mem (f.mem (by omega))
    have g := ih (by omega) hj
    have h' := e.unit
    have := f.bound
    rw [show t+1-(r+i)=t-r+(1-i) by omega]
    rw [←idx,←hj] at e
    exact Bridge.append_edge g (edge e)

theorem unroll (g : Walk F.net F.pin.red i j w) :
    F.Run (i+1+j) (i+1) (F.book.get w) := by
  induction g with
  | start e =>
    simp only [pin,decide_eq_true_eq] at e
    rw [e]
    exact Run.chain F.length
  | @red i j v w f e ih =>
    simp [net] at e
    rw [Nat.add_right_comm (i+1) 1]
    exact ih.step e
  | @blue i j v w f e ih =>
    simp [net] at e
    exact ih.step e

theorem to_run (g : InputWalk F.net F.pin i j w) :
    F.Run (i+j) i (F.book.get w) := by
  cases g with
  | red e => exact unroll e
  | blue e =>
    have bad : ∀ {i j w}, Walk F.net empty i j w → False := by
      intro i j w v
      induction v with
      | start h => simp [empty] at h
      | red _ _ ih | blue _ _ ih => exact ih
    exact False.elim (bad e)

theorem point_iff (fa : F.A.Nodup) (fb : F.B.Nodup) (ht : 0<i+j) :
    IsPoint (inputSet F.net F.pin i j) w ↔ F.Alone (i+j) i (F.book.get w) := by
  constructor
  · intro h
    refine ⟨to_run (inputWalk_complete _ _ _ _ _ h.hit),?_⟩
    intro v g
    obtain ⟨w',hw⟩ := List.get_of_mem (g.mem ht)
    have a := to_walk g ht hw
    rw [show i+j-i=j by omega] at a
    have z := inputWalk_sound _ _ a
    rw [h w'] at z
    have : w'=w := by simpa [single] using z
    subst w';exact hw.symm
  intro h w'
  by_cases eq : w'=w
  · subst w'
    have z := to_walk h.1 ht rfl
    rw [show i+j-i=j by omega] at z
    simpa [single] using inputWalk_sound _ _ z
  have ne : inputSet F.net F.pin i j w'≠true := by
    intro yes
    have f := to_run (inputWalk_complete _ _ _ _ _ yes)
    exact eq (same (nodup fa fb) (h.2 _ f))
  simp [single,eq,ne]


private theorem mem_sum (h : i∈L) : i≤L.sum := by
  induction L with
  | nil => simp at h
  | cons a L ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl|e
    · omega
    have := ih e;omega

theorem reachable (fa : F.A.Nodup) (fb : F.B.Nodup) : LocallyReachable F.net F.ports := by
  have addr (p : Fin F.book.length) : ∃ t r, 0<t ∧ F.Alone t r (F.book.get p) :=
    addressed (F.book.get_mem p)
  let time := fun p => Classical.choose (addr p)
  let T := List.ofFn time
  refine ⟨T.sum+1,Nat.succ_pos _,?_⟩
  intro p
  have b : time p ≤ T.sum := mem_sum (List.mem_ofFn.mpr ⟨p,rfl⟩)
  have ex : ∃ r, 0<time p ∧ F.Alone (time p) r (F.book.get p) :=
    Classical.choose_spec (addr p)
  obtain ⟨r,h,g⟩ := ex
  have := g.1.bound
  have eq : r+(time p-r)=time p := by omega
  refine ⟨0,⟨r,by omega⟩,⟨time p-r,by omega⟩,by dsimp;omega,by dsimp;omega,?_⟩
  exact (point_iff (w:=p) (i:=r) (j:=time p-r) fa fb (by omega)).mpr (by rw [eq];exact g)

theorem graph_lower (fa : F.A.Nodup) (fb : F.B.Nodup)
    (h : IsReachableIn F.net F.ports t) : F.P≤t*F.J := by
  have m : F.goal∈F.book := mem.mpr ⟨F.hand,F.Mpos⟩
  obtain ⟨p,hp⟩ := List.get_of_mem m
  obtain ⟨_,i,j,z,k,l⟩ := h.2 p
  have f := (point_iff (w:=p) (i:=i.val) (j:=j.val) fa fb z).mp l
  rw [hp] at f
  exact Nat.le_trans (first_lower f) (Nat.mul_le_mul_right _ k)

theorem graph_bounds (fa : F.A.Nodup) (fb : F.B.Nodup) :
    F.pin.red=single F.root ∧ F.pin.blue=empty ∧ LocallyReachable F.net F.ports ∧
      ∀ t, IsReachableIn F.net F.ports t → F.P≤t*F.J :=
  ⟨(pin_exact fa fb).1,(pin_exact fa fb).2,reachable fa fb, fun _ => graph_lower fa fb⟩

end Rig

end ILR.Joint.Previsit.Reset
