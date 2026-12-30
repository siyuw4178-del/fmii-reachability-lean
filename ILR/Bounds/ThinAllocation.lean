import ILR.Bounds.ThinGraph

namespace ILR.Joint.Direct.Thin
open Free
open Bridge (lcmList list_spec list_pos Fee Tiny absolute present square cube cubeRoot cube_spec
  heavy_light big_cost reduce_row absolute_bound overhead_power)
open Spectrum (Prime)
variable {a b c d i j k l n m x y r s t p q z Y K H0 : Nat} {A B C D' E : Row}
  {f : Nat × Nat → Nat × Nat → Nat}

def dirt (k : Nat) := k*k+2
def gateCount (n : Nat) := 6*bits n+1
def Cap (n K : Nat) : Prop :=
  ∀ F : Rig, Safe F → F.W+F.M+dirt F.k≤n → F.P≤K

/-- Charge the two boundary periods once, and use their entire length as
    the hand of the clock. No assumption of primitive periods is needed. -/
theorem borders (z : Side x y A B) (fst : (a,b)∈A) (snd : (c,d)∈B) :
    ∃ a' b' c' d', (a',b')∈A ∧ (c',d')∈B ∧ 0<a'+c' ∧ 0<b'+d' ∧
      Side (a'+c') (b'+d') A B := by
  have cross : ∀ i j p q, (i,j)∈A → (p,q)∈B → 0<det i j p q := by
    intro i j p q u v
    have h := z.1 _ u
    have g := z.2 _ v
    exact cut_increasing (strict_length h).1 (strict_length g).2 h g
  obtain ⟨_,_,a',b',_,u,f⟩ := extremes (S:=fun i j => (i,j)∈A) (n:=mass A)
    (fun _ _ h => ⟨(strict_length (z.1 _ h)).1,mass_ge h⟩) fst
  obtain ⟨c',d',_,_,v,_,g⟩ := extremes (S:=fun i j => (i,j)∈B) (n:=mass B)
    (fun _ _ h => ⟨(strict_length (z.2 _ h)).2,mass_ge h⟩) snd
  have h := cross _ _ _ _ u v
  have pos : 0<a'*d' := by unfold det at h;rw [← Int.ofNat_mul,← Int.ofNat_mul] at h;omega
  have p : 0<a' := by
    by_cases t : a'=0
    · simp [t] at pos
    omega
  have q : 0<d' := by
    by_cases t : d'=0
    · simp [t] at pos
    omega
  refine ⟨a',b',c',d',u,v,by omega,by omega,?_,?_⟩
  · rintro ⟨i,j⟩ z
    have e := (f _ _ z).2
    have e' := cross _ _ _ _ z v
    simp only [det,Int.ofNat_add,Int.mul_add] at e e' ⊢;omega
  · rintro ⟨i,j⟩ z
    have e := (g _ _ z).1
    have e' := cross _ _ _ _ u z
    simp only [det,Int.ofNat_add,Int.add_mul] at e e' ⊢;omega

theorem mass_join (A B : Row) : mass (A++B)=mass A+mass B := by
  induction A with
  | nil => simp [mass]
  | cons x l ih =>
    simp only [List.cons_append,mass,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem pull (h : (a,b)∈A) :
    ∃ C : Row, C⊆A ∧ A⊆(a,b)::C ∧ mass C+a+b=mass A := by
  obtain ⟨s,t,rfl⟩ := List.append_of_mem h
  refine ⟨s++t,?_,?_,?_⟩
  · intro u g
    rcases List.mem_append.mp g with l|r
    · exact List.mem_append_left _ l
    exact List.mem_append_right _ (List.mem_cons_of_mem _ r)
  · intro u g
    rcases List.mem_append.mp g with l|r
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ l)
    rcases List.mem_cons.mp r with v|w
    · exact List.mem_cons.mpr (.inl v)
    exact List.mem_cons_of_mem _ (List.mem_append_right _ w)
  rw [mass_join,mass_join,show mass ((a,b)::t)=a+b+mass t by simp [mass]];omega

theorem mass_min (h : ∀ u∈A, 0<u.1+u.2) : A.length≤mass A := by
  induction A with
  | nil => simp
  | cons u l ih =>
    have := h _ List.mem_cons_self
    have v := ih (fun _ g => h _ (List.mem_cons_of_mem _ g))
    rw [List.length_cons,show mass (u::l)=u.1+u.2+mass l by simp [mass]];omega

theorem free_up (h : (a,b)∈A) (m : Nat) (nz : ∀ u∈A, 0<u.1+u.2) :
    ∃ C U : Row, U⊆A ∧ C⊆A ∧ A⊆U++C ∧ U.length≤m+1 ∧ mass C≤mass A ∧
      (C≠[] → mass C+a+b+m≤mass A) := by
  obtain ⟨T,ta,at',x⟩ := pull h
  refine ⟨T.drop m,(a,b)::T.take m,?_,List.Subset.trans (List.drop_subset m _) ta,?_,?_,?_,?_⟩
  · intro u t
    rcases List.mem_cons.mp t with rfl|g
    · exact h
    exact ta (List.take_subset _ _ g)
  · rw [List.cons_append,List.take_append_drop];exact at'
  · rw [List.length_cons,List.length_take];omega
  · have e := mass_join (T.take m) (T.drop m)
    rw [List.take_append_drop] at e
    omega
  intro ne
  have l : m<T.length := Nat.lt_of_not_ge (fun g => ne (List.drop_eq_nil_of_le g))
  have h := mass_min (A:=T.take m) (fun u f => nz u (ta (List.take_subset _ _ f)))
  rw [List.length_take] at h
  have e := mass_join (T.take m) (T.drop m)
  rw [List.take_append_drop] at e
  omega

theorem exposure (n : Nat) : n*(n*n) ≤ period (gateCount n) := by
  have v : n≤2^bits n := Nat.le_of_lt Nat.lt_log2_self
  exact Nat.le_trans (mulbits v (mulbits v v)) (Bridge.period_ge (by unfold gateCount;omega))

end ILR.Joint.Direct.Thin
