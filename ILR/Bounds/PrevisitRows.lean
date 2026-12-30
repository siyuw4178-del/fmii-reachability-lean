import ILR.Bounds.PrevisitGates

namespace ILR.Joint.Previsit
open Free Spectrum
open Bridge (lcmList list_spec list_pos Fee Tiny absolute present square cube cubeRoot cube_spec
  heavy_light big_cost reduce_row absolute_bound overhead_power)
variable {a b c d i j k l n m x y r s t p q z h Y K : Nat} {A B C D : Row} {L S : List Nat}
  {u v : Nat × Nat}

def Clean (A : Row) := A.Nodup ∧ ∀ u∈A, ∀ v∈A, wedge u v=0 → u=v

theorem prune (A : Row) :
    ∃ C : Row, C⊆A ∧ mass C≤mass A ∧ Clean C ∧ ∀ u∈A, ∃ v∈C, wedge u v=0 := by
  induction A with
  | nil => exact ⟨[],List.Subset.refl _,Nat.le_refl _,⟨.nil,by simp⟩,by simp⟩
  | cons u A ih =>
    obtain ⟨C,sub,m,c,t⟩ := ih
    by_cases e : ∃ v∈C, wedge u v=0
    · refine ⟨C,fun _ h => List.mem_cons_of_mem _ (sub h),?_,c,?_⟩
      · rw [show mass (u::A)=u.1+u.2+mass A by simp [mass]];omega
      intro v h
      rcases List.mem_cons.mp h with rfl|f
      · exact e
      exact t _ f
    have z : wedge u u=0 := by simp [wedge,det,Int.mul_comm]
    have ns : u∉C := fun h => e ⟨u,h,z⟩
    refine ⟨u::C,List.cons_subset_cons _ sub,?_,⟨List.nodup_cons.mpr ⟨ns,c.1⟩,?_⟩,?_⟩
    · simp only [mass,List.map_cons,List.sum_cons] at m ⊢;omega
    · intro a ia b jb f
      rcases List.mem_cons.mp ia with rfl|i <;> rcases List.mem_cons.mp jb with rfl|j
      · rfl
      · exact False.elim (e ⟨b,j,f⟩)
      · rw [wedge,flip_det] at f
        exact False.elim (e ⟨a,i,Int.neg_eq_zero.mp f⟩)
      exact c.2 _ i _ j f
    intro a i
    rcases List.mem_cons.mp i with rfl|i
    · exact ⟨_,List.mem_cons_self,z⟩
    obtain ⟨v,w,g⟩ := t a i
    exact ⟨v,List.mem_cons_of_mem _ w,g⟩

theorem length_le (h : A.Nodup) (sub : A⊆B) : A.length ≤ B.length := by
  induction A generalizing B with
  | nil => simp
  | cons t A ih =>
    obtain ⟨notin,nd⟩ := List.nodup_cons.mp h
    have : A ⊆ B.erase t := by
      intro w hw
      have ne : w≠t := by intro e; subst w; contradiction
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem _ hw))
    have s := ih nd this
    have mem := sub List.mem_cons_self
    have := List.length_pos_of_mem mem
    rw [List.length_erase_of_mem mem] at s
    rw [List.length_cons]
    omega

theorem count (h : A.Nodup) (u : mass A≤n) (j0 : n<cube (j+1)) :
    A.length≤2*square j := by
  obtain ⟨C,p,_,c⟩ := reduce_row j u
  have := length_le h p
  have := Bridge.quotient_le j0
  unfold square at *
  omega

def below (A : Row) (a b : Nat) := A.filter fun w => decide (0<det a b w.1 w.2)
def addr (A : Row) (a b : Nat) := (below A a b).length+1

theorem at_most (u : (a,b)∈A) (nd : A.Nodup) : addr A a b≤A.length := by
  have ne : (a,b)∉below A a b := by simp [below,det,Int.mul_comm]
  have nod : (below A a b).Nodup := nd.sublist List.filter_sublist
  exact length_le (List.nodup_cons.mpr ⟨ne,nod⟩) (List.cons_subset.mpr ⟨u,List.filter_sublist.subset⟩)

theorem addr_lt (_u : (a,b)∈A) (v : (c,d)∈A) (g : 0<det a b c d) (nd : A.Nodup) :
    addr A c d < addr A a b := by
  have ne : (c,d)∉below A c d := by simp [below,det,Int.mul_comm]
  have nod : (below A c d).Nodup := nd.sublist List.filter_sublist
  have sub : (c,d)::below A c d ⊆ below A a b := by
    apply List.cons_subset.mpr
    refine ⟨List.mem_filter.mpr ⟨v,decide_eq_true g⟩,?_⟩
    intro w h
    obtain ⟨f,s⟩ := List.mem_filter.mp h
    have e := of_decide_eq_true s
    exact List.mem_filter.mpr ⟨f,decide_eq_true (cut_increasing
      (strict_length g).1 (strict_length e).2 g e)⟩
  have := length_le (List.nodup_cons.mpr ⟨ne,nod⟩) sub
  rw [List.length_cons] at this
  unfold addr;omega

theorem addr_order (u : (a,b)∈A) (v : (c,d)∈A) (cl : Clean A)
    (h : addr A a b < addr A c d) : 0<det c d a b := by
  have e := flip_det c d a b
  by_cases t : det a b c d=0
  · have h' := cl.2 _ u _ v t
    cases h';omega
  apply Int.lt_of_not_ge
  intro z
  have := addr_lt u v (by omega) cl.1
  omega

theorem addr_unique (u : (a,b)∈A) (v : (c,d)∈A) (cl : Clean A)
    (h : addr A a b = addr A c d) : (a,b)=(c,d) := by
  apply cl.2 _ u _ v
  change det a b c d=0
  have e := flip_det c d a b
  by_cases t : 0<det a b c d
  · have := addr_lt u v t cl.1;omega
  by_cases t : 0<det c d a b
  · have := addr_lt v u t cl.1;omega
  omega

end ILR.Joint.Previsit
