import ILR.Bounds.PrevisitBook

namespace ILR.Joint.Previsit
open Free Spectrum
open Bridge (Slot red blue shade_len mstep lcmList list_spec list_pos slots slots_len
  front front_zero front_bound aligned_prefix residual color_step front_step)
open Direct (addR addL scaleR scaleL)
variable {a b c d i j k l n m x y r s t p q z h : Nat} {A B : Row} {L : List Nat}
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
  ⟨0,by rw [book_size,size];omega⟩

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
  | addr w => have := (low w).2.2.1;simp at eq;omega
  | partR | partB => have := F.length;simp at eq;omega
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
    (h : IsReachableIn F.net F.ports t) : F.L+2+F.M*Nat.lcm F.P F.Q ≤ t := by
  have m : goal∈F.book := mem.mpr ⟨List.mem_cons_self,by decide,F.Mpos⟩
  obtain ⟨p,hp⟩ := List.get_of_mem m
  obtain ⟨_,i,j,z,k,l⟩ := h.2 p
  have f := (point_iff (w:=p) (i:=i.val) (j:=j.val) fa fb z).mp l
  rw [hp] at f
  exact Nat.le_trans (first_lower f) k

theorem graph_bounds (fa : F.A.Nodup) (fb : F.B.Nodup) :
    F.pin.red=single F.root ∧ F.pin.blue=empty ∧ LocallyReachable F.net F.ports ∧
      ∀ t, IsReachableIn F.net F.ports t → F.L+2+F.M*Nat.lcm F.P F.Q ≤ t :=
  ⟨(pin_exact fa fb).1,(pin_exact fa fb).2,reachable fa fb, fun _ => graph_lower fa fb⟩

end Rig
end ILR.Joint.Previsit
