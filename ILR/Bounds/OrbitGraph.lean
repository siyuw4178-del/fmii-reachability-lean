import ILR.Bounds.OrbitNoReturn

namespace ILR.Joint.Direct
open Free
open Bridge (Slot)
variable {a b c d i j k l n m x y r s t : Nat} {A B : Row}
variable {F : Rig} {u v : Node} {q : Slot} {e : Bool}
variable {p w z : Fin n}
open Classical

/-- The target hand forces at least one full period after the masked initial visit. -/
theorem target_lower (room : F.book.length≤n)
    (h : IsReachableIn (net F n) (ports F n) m) : F.size≤m := by
  have big := F.large
  obtain ⟨p,tag⟩ := tag_of room
    (Run.mem (hand_run F 0 (by omega : 0<F.M) (Nat.le_refl _)) (by simp)) (by simp)
  obtain ⟨r,i,j,_,len,z⟩ := h.2 p
  have eq : r=0 := by
    cases r using Fin.cases with
    | zero => rfl
    | succ w =>
      simp only [ports,Fin.cases_succ] at z
      exact False.elim (cannot_feed (inputWalk_complete _ _ _ _ _ z.hit) _ tag)
  simp only [eq,ports,Fin.cases_zero] at z
  exact Nat.le_trans (first ((main_iff room tag).mp z)) len

theorem hand_witness (F : Rig) (h : 0<t) (b : t≤F.M) :
    ∃ i j, 0<i+j ∧ i+j≤F.size ∧ Alone F i j (.hand t) := by
  by_cases q : t<F.M
  · have len : F.R 0 t + F.S 0 t=t := by simp [F.length]
    have : F.M≤F.size := Nat.le_mul_of_pos_right _ (by omega)
    exact ⟨_,_,by rw [len];omega,by rw [len];omega,hand_unique F h q⟩
  rw [show t=F.M by omega]
  have endt := (isolation F F.wait).mpr ⟨F.wait_pos,Nat.dvd_refl _⟩
  have len : F.R F.wait F.M + F.S F.wait F.M = F.size := by
    rw [F.length,←Nat.mul_succ];rfl
  have := F.size_pos
  exact ⟨_,_,by rw [len];omega,by omega,endt⟩

theorem hand_range (tag : Index F (.hand t) p) : 0<t ∧ t≤F.M := by
  have h : Node.hand t ∈ F.book := List.mem_of_getElem? tag.1
  simp [Rig.book,chain,masks,row] at h
  obtain ⟨i,b,rfl⟩ := h
  omega

theorem system_exact (room : F.book.length≤n) (m : Nat) :
    IsReachableIn (net F n) (ports F n) m ↔ F.size≤m := by
  refine ⟨target_lower room,?_⟩
  intro b
  have big := F.large
  have := F.size_pos
  refine ⟨by omega,?_⟩
  intro p
  by_cases f : Away F p
  · refine ⟨p.succ,⟨1,by omega⟩,⟨0,by omega⟩,by dsimp;omega,by dsimp;omega,?_⟩
    simpa only [ports,Fin.cases_succ] using private_hit f
  have : ∃ t, Index F (.hand t) p := by
    exact Classical.byContradiction (fun g => f (fun k a => g ⟨k,a⟩))
  obtain ⟨t,z⟩ := this
  obtain ⟨i,j,h,e,g⟩ := hand_witness F (hand_range z).1 (hand_range z).2
  refine ⟨0,⟨i,by omega⟩,⟨j,by omega⟩,h,by dsimp;omega,?_⟩
  simpa only [ports,Fin.cases_zero] using (main_iff room z).mpr g


theorem graph_exact (F : Rig) (space : F.W+(F.k*F.k+3)*F.M≤n) (m : Nat) :
    IsReachableIn (net F n) (ports F n) m ↔
    F.M*(Nat.lcm F.P F.Q+1)≤m := by
  rw [←book_size] at space
  exact system_exact space m

end ILR.Joint.Direct
