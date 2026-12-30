import ILR.Bounds.TailIndex

namespace ILR.Joint.Tail.Thin
open Free Spectrum
open Bridge (Slot red blue shade_len front front_zero color_step mstep lcmList list_spec list_pos aligned_prefix slots slots_len)
variable {a b c d i j k l n m x y r s t p z Y : Nat} {A B : Row} {L : List Nat}

variable {F : Rig} {u v : Node} {q : Slot} {e : Bool}

variable {p w b' : Fin n}
open Classical

theorem protect (s : Index F (.hand 1) p) (bnd : Index F .block b') :
    Shield.Protect (net F n) p b' := by
  refine ⟨?_,?_,?_,?_⟩
  · simp only [net,decide_eq_true_eq]
    exact ⟨_,_,bnd,bnd,.holdR⟩
  · simp only [net,decide_eq_true_eq]
    exact ⟨_,_,bnd,bnd,.holdB⟩
  · intro e;subst b';cases bnd.same s
  intro w g
  simp only [net,decide_eq_true_eq] at g
  obtain ⟨u,v,_,f,e⟩ := g
  exact e.red_in rfl (f.same s)

theorem graph_bounds (safe : Safe F)
    (space : F.W+F.M+(F.k*F.k+2)≤n) :
    ∃ U : Inputs n (n+1), IsReachableIn (net F n) U (finish F) ∧
      ∀ m, IsReachableIn (net F n) U m → F.P≤F.toll*m*F.tax := by
  rw [←book_size] at space
  have g := F.large
  obtain ⟨p,s⟩ := tag_of space (u:=.hand 1) (by
    apply List.mem_append.mpr;left;exact List.mem_map.mpr ⟨0,List.mem_range.mpr (by omega),rfl⟩)
    (by simp)
  obtain ⟨b,t⟩ := tag_of space (u:=.block) (by simp [book]) (by simp)
  refine ⟨Shield.ports (main F n) p b,?_,?_⟩
  · apply (Shield.lift_iff (protect s t) _ _).mpr
    have v : F.x*trigger F+1 + F.y*trigger F = finish F := by
      rw [finish,Rig.M,Nat.add_mul];omega
    exact ⟨_,_,by omega,by omega,(main_iff space s).mpr (enough F)⟩
  intro m h
  obtain ⟨i,j,_,l,v⟩ := (Shield.lift_iff (protect s t) _ _).mp h
  exact Nat.le_trans (first safe ((main_iff space s).mp v))
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ l))

def Cap (n K : Nat) := ∀ F : Rig, Safe F → F.W + F.M + (F.k*F.k+2)≤n →
    F.P≤ F.toll*K*F.tax

end ILR.Joint.Tail.Thin
