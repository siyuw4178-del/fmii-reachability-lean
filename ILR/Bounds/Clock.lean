import ILR.Bounds.Charge
namespace ILR.Joint.Bridge
open Free
variable {a b c d i j k l n m x y r s : Nat} {A B : Row}

def dues (A B : Row) (x y : Nat) :=
  A.flatMap (fun u => B.map (fun v => charge u.1 u.2 v.1 v.2 x y))

def lcmList (T : List Nat) := T.foldr Nat.lcm 1

def clock (A B : Row) (x y : Nat) := lcmList (dues A B x y)

theorem list_spec (T : List Nat) (k : Nat) : lcmList T ∣ k ↔ ∀ t∈T, t∣k := by
  induction T with
  | nil => simp [lcmList]
  | cons p T ih =>
    change Nat.lcm p (lcmList T) ∣ k ↔ _
    constructor
    · intro h t g
      rcases List.mem_cons.mp g with rfl|f
      · exact Nat.dvd_trans (Nat.dvd_lcm_left _ _) h
      exact ih.mp (Nat.dvd_trans (Nat.dvd_lcm_right _ _) h) _ f
    · intro z
      exact Nat.lcm_dvd (z _ List.mem_cons_self) (ih.mpr (fun _ h => z _ (List.mem_cons_of_mem _ h)))

theorem list_pos (T : List Nat) (h : ∀ t∈T, 0<t) : 0<lcmList T := by
  induction T with
  | nil => simp [lcmList]
  | cons p T ih =>
    change 0<Nat.lcm p (lcmList T)
    have := ih (fun _ e => h _ (List.mem_cons_of_mem _ e))
    have := h p List.mem_cons_self
    exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))

theorem clock_pos (z : Side x y A B) : 0<clock A B x y := by
  apply list_pos
  intro t ht
  obtain ⟨u,hu,mem⟩ := List.mem_flatMap.mp ht
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp mem
  have left := z.1 u hu
  have right := z.2 v hv
  have := cut_increasing (strict_length left).1 (strict_length right).2 left right
  exact pay_pos (Int.natAbs_pos.mpr (by omega))

theorem clock_test (A B : Row) (x y k : Nat) :
    clock A B x y∣k ↔ ∀ u∈A, ∀ v∈B, charge u.1 u.2 v.1 v.2 x y∣k := by
  unfold clock
  rw [list_spec]
  constructor
  · intro h u hu v hv
    exact h _ (List.mem_flatMap.mpr ⟨u,hu,List.mem_map.mpr ⟨v,hv,rfl⟩⟩)
  · intro h t ht
    obtain ⟨u,hu,mem⟩ := List.mem_flatMap.mp ht
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp mem
    exact h u hu v hv

def openPair (A B : Row) (x y k : Nat) :=
  ∃ u∈A, ∃ v∈B, competes u.1 u.2 v.1 v.2 (x*k) (y*k)

theorem clock_iff (z : Side x y A B) (k : Nat) :
    ¬openPair A B x y k ↔ clock A B x y ∣ k := by
  rw [clock_test]
  constructor
  · intro h u hu v hv
    exact Classical.byContradiction fun e =>
      h ⟨u,hu,v,hv,(bridge_period (z.1 u hu) (z.2 v hv) k).mpr e⟩
  · rintro h ⟨u,hu,v,hv,e⟩
    exact (bridge_period (z.1 u hu) (z.2 v hv) k).mp e (h _ hu _ hv)

theorem first_clear (z : Side x y A B) :
    0<clock A B x y ∧ ¬openPair A B x y (clock A B x y) ∧
      ∀ k, 0<k → k<clock A B x y → openPair A B x y k := by
  refine ⟨clock_pos z,(clock_iff z _).mpr (Nat.dvd_refl _),?_⟩
  intro k h g
  exact Classical.byContradiction fun e => (Nat.not_le_of_lt g) (Nat.le_of_dvd h ((clock_iff z k).mp e))

end ILR.Joint.Bridge
