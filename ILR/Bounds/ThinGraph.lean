import ILR.Bounds.ThinShield

namespace ILR.Joint.Direct.Thin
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

theorem system_exact (room : (book F).length≤n) (safe : Safe F)
    (s : Index F (.hand 1) p) (bnd : Index F .block b') (m : Nat) :
    IsReachableIn (net F n) (Shield.ports (main F n) p b') m ↔ finish F≤m := by
  rw [Shield.lift_iff (protect s bnd)]
  constructor
  · rintro ⟨i,j,_,l,h⟩
    exact Nat.le_trans (first safe ((main_iff room s).mp h)) l
  intro g
  have e := (isolation safe (trigger F)).mpr ⟨trigger_pos _,Nat.dvd_refl _⟩
  have t : F.x*trigger F+1 + F.y*trigger F = finish F := by
    rw [finish,Rig.M,Nat.add_mul];omega
  exact ⟨_,_,by omega,by omega,(main_iff room s).mpr e⟩

theorem graph_exact (safe : Safe F)
    (space : F.W+F.M+(F.k*F.k+2)≤n) :
    ∃ U : Inputs n (n+1), ∀ m, IsReachableIn (net F n) U m ↔ finish F≤m := by
  rw [←book_size] at space
  have g := F.large
  obtain ⟨p,s⟩ := tag_of space (u:=.hand 1) (by
    apply List.mem_append.mpr;left;exact List.mem_map.mpr ⟨0,List.mem_range.mpr (by omega),rfl⟩)
    (by simp)
  obtain ⟨b,t⟩ := tag_of space (u:=.block) (by simp [book]) (by simp)
  exact ⟨_,system_exact space safe s t⟩

/-- The main branch pays only M + k² + 2 states beyond the two rows.
    In particular the small masks need not run k² copies of the hand. -/
theorem size_ge (F : Rig) : F.P≤finish F := by
  have := Nat.le_of_dvd (trigger_pos F) (Nat.dvd_lcm_left F.P (order F))
  have l := Nat.le_mul_of_pos_left (trigger F) (show 0<F.M by have := F.large;omega)
  unfold finish
  omega

end ILR.Joint.Direct.Thin
