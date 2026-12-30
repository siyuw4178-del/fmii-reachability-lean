import ILR.Bounds.NoReturn

namespace ILR.Joint.Bridge
open Free
variable {a b c d i j k l n m x y r s t : Nat} {A B : Row}
variable {D : Machine} {u v : Node} {q : Slot} {e : Bool}
variable {p w z : Fin n}
open Classical

/-- The target hand forces at least one full period after the two masked visits. -/
theorem target_lower (room : D.book.length≤n)
    (h : IsReachableIn (net D n) (ports D n) m) : D.size≤m := by
  have big := D.large
  obtain ⟨p,tag⟩ := tag_of room
    (Run.mem (hand_run D 0 (by omega : 0<D.M) (Nat.le_refl _)) (by simp)) (by simp)
  obtain ⟨r,i,j,_,len,z⟩ := h.2 p
  have eq : r=0 := by
    cases r using Fin.cases with
    | zero => rfl
    | succ w =>
      simp only [ports,Fin.cases_succ] at z
      exact False.elim (cannot_feed (inputWalk_complete _ _ _ _ _ z.hit) _ tag)
  simp only [eq,ports,Fin.cases_zero] at z
  exact Nat.le_trans (first ((main_iff room tag).mp z)) len

theorem hand_witness (D : Machine) (h : 0<t) (b : t≤D.M) :
    ∃ i j, 0<i+j ∧ i+j≤D.size ∧ Alone D i j (.hand t) := by
  by_cases q : t<D.M
  · have len : D.R 0 t + D.S 0 t=t := by simp [D.length]
    have : D.M≤D.size := Nat.le_mul_of_pos_right _ (by omega)
    exact ⟨_,_,by rw [len];omega,by rw [len];omega,hand_unique D h q⟩
  rw [show t=D.M by omega]
  let k := clock D.A D.B D.x D.y
  have endt := (isolation D k (clock_pos D.side)).mpr (Nat.dvd_refl _)
  have len : D.R (k+1) D.M + D.S (k+1) D.M = D.size := by
    rw [D.length,← Nat.mul_succ];rfl
  have : 0<D.size := Nat.mul_pos (by omega) (by omega)
  exact ⟨_,_,by rw [len];omega,by omega,endt⟩

-- First occurrences in the book are genuine hands, not unrealizable labels.
theorem hand_range (tag : Tag D (.hand t) p) : 0<t ∧ t≤D.M := by
  have h : Node.hand t ∈ D.book := List.mem_of_getElem? tag.1
  simp only [Machine.book,List.mem_append,List.mem_map,chain,List.mem_range,
      List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with ⟨i,u,v⟩|⟨_,_,f⟩|⟨_,_,f⟩|⟨_,_,g⟩|zz|zz
  · cases v;omega
  · cases f
  · cases f
  · simp [blossom] at g
  · cases zz
  · cases zz

theorem system_exact (room : D.book.length≤n) (m : Nat) :
    IsReachableIn (net D n) (ports D n) m ↔ D.size≤m := by
  refine ⟨target_lower room,?_⟩
  intro b
  have big := D.large
  have : 0<D.size := Nat.mul_pos (by omega) (by omega)
  refine ⟨by omega,?_⟩
  intro p
  by_cases f : Away D p
  · refine ⟨p.succ,⟨1,by omega⟩,⟨0,by omega⟩,by dsimp;omega,by dsimp;omega,?_⟩
    simpa only [ports,Fin.cases_succ] using private_hit f
  have : ∃ t, Tag D (.hand t) p := by
    exact Classical.byContradiction (fun g => f (fun k a => g ⟨k,a⟩))
  obtain ⟨t,z⟩ := this
  obtain ⟨i,j,h,e,g⟩ := hand_witness D (hand_range z).1 (hand_range z).2
  refine ⟨0,⟨i,by omega⟩,⟨j,by omega⟩,h,by dsimp;omega,?_⟩
  simpa only [ports,Fin.cases_zero] using (main_iff room z).mpr g

theorem graph_lower (h : 2≤k) (space : 20*k≤n+4) (l : Nat) :
    ∃ (G : Graph n) (U : Inputs n (n+1)) (t : Nat),
      cutValue k ≤ t*overhead k l ∧ ∀ m, IsReachableIn G U m ↔ t≤m := by
  obtain ⟨A,B,x,y,v,f⟩ := optimal h
  obtain ⟨_,_,sz,pos,pos',dir,z⟩ := v
  let D : Machine := ⟨A,B,x,y,pos,pos',z⟩
  have room : D.book.length≤n := by
    have u := book_size (D:=D) dir
    change D.book.length+4≤20*(mass A+mass B) at u;omega
  obtain ⟨P,p,le,g⟩ := recover_clock (by omega : 0<k) l sz (by omega) z
  have low := f _ (Nat.mul_pos (clock_pos z) p) g
  have size : clock A B x y ≤ D.size := by
    have big := D.large
    exact Nat.le_trans (Nat.le_add_right _ 2) (Nat.le_mul_of_pos_left _ (by omega))
  exact ⟨net D n,ports D n,D.size,Nat.le_trans low (Nat.mul_le_mul size le),system_exact room⟩

end ILR.Joint.Bridge
