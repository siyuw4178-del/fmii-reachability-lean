import ILR.Bounds.TrimTransfer
import ILR.Bounds.SlotPrice

namespace ILR.Joint.Trim
open Free Bridge
variable {a b c d i j k l n m x y r s t p q Y K : Nat} {A B C D E : Row}
  {f : Nat × Nat → Nat × Nat → Nat}

theorem peak (h : A≠[]) : ∃ u∈A, ∀ v∈A, v.1+v.2≤u.1+u.2 := by
  induction A with
  | nil => contradiction
  | cons p A ih =>
    by_cases z : A=[]
    · simp [z]
    obtain ⟨u,e,g⟩ := ih z
    by_cases f : p.1+p.2≤u.1+u.2
    · refine ⟨u,List.mem_cons_of_mem _ e,?_⟩
      intro v w
      rcases List.mem_cons.mp w with rfl|m
      · exact f
      exact g _ m
    refine ⟨p,List.mem_cons_self,?_⟩
    intro v w
    rcases List.mem_cons.mp w with rfl|m
    · omega
    have := g _ m;omega

theorem drop_mass {u : Nat × Nat} (h : u∈A) :
    mass A = u.1+u.2+mass (A.erase u) := by
  have a := Slots.erase_coord Prod.fst h
  have b := Slots.erase_coord Prod.snd h
  have x := Volume.add_rows A
  have y := Volume.add_rows (A.erase u)
  unfold Volume.X Volume.Yc at x y
  omega

/-- Remove the r most expensive endpoints. In an empty tail the directional
    credit is vacuous; uncut mass still bounds remaining mass. -/
theorem peel (A : Row) (r : Nat) :
    ∃ C E, C⊆A ∧ E⊆A ∧ A⊆E++C ∧ E.length≤r ∧ mass C≤mass A ∧
      ∀ u∈C, mass C + r*(u.1+u.2) ≤ mass A := by
  induction r generalizing A with
  | zero =>
    exact ⟨A,[],fun _ h => h,by simp,by simp,by simp,by simp,by simp⟩
  | succ r ih =>
    by_cases z : A=[]
    · exact ⟨[],[],by simp,by simp,by simp [z],by simp,by simp [z],by simp⟩
    obtain ⟨u,f,t⟩ := peak z
    obtain ⟨C,E,g,w,m,k,l,e⟩ := ih (A.erase u)
    have a := drop_mass f
    refine ⟨C,u::E,fun _ h => List.mem_of_mem_erase (g h),?_,?_,by simp [k],by omega,?_⟩
    · intro v h
      rcases List.mem_cons.mp h with rfl|b
      · exact f
      exact List.mem_of_mem_erase (w b)
    · intro v h
      by_cases b : v=u
      · subst v;exact List.mem_append_left _ List.mem_cons_self
      exact List.mem_cons_of_mem _ (m ((List.mem_erase_of_ne b).mpr h))
    intro v h
    have := e _ h
    have := t _ (List.mem_of_mem_erase (g h))
    rw [Nat.succ_mul]
    omega

end ILR.Joint.Trim
