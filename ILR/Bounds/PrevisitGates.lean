import ILR.Bounds.PrevisitPowers

namespace ILR.Joint.Previsit
open Free Spectrum
open Bridge (lcmList list_spec list_pos Fee Tiny absolute present square cube cubeRoot cube_spec
  heavy_light big_cost reduce_row absolute_bound overhead_power)
variable {a b c d i j k l n m x y r s t p q z h Y K : Nat} {A B C D : Row} {L S : List Nat}
  {u v : Nat × Nat}

open Classical in
noncomputable def gates (k : Nat) := (List.range (k+1)).filter fun a => decide (Mark k a)
theorem mem_gate : a∈gates k ↔ Mark k a := by
  simp only [gates,List.mem_filter,List.mem_range,decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨Nat.lt_succ_of_le h.2.1,h⟩⟩

theorem cost_gates (k : Nat) : (gates k).sum≤(k+1)*k := by
  have len : (gates k).length≤k+1 := by
    rw [gates]
    exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  have aux (T : List Nat) (h : ∀ t∈T, t≤k) : T.sum≤T.length*k := by
    induction T with
    | nil => simp
    | cons x T ih =>
      have g := h x List.mem_cons_self
      have f := ih fun _ e => h _ (List.mem_cons_of_mem _ e)
      rw [List.sum_cons,List.length_cons,Nat.succ_mul];omega
  exact Nat.le_trans (aux _ (fun _ h => (mem_gate.mp h).2.1)) (Nat.mul_le_mul_right _ len)

theorem period_gates (big : 4≤k) : lcmList (gates k)=period k := by
  apply Nat.dvd_antisymm
  · apply (list_spec _ _).mpr
    intro a e
    obtain ⟨l,h,_⟩ := mem_gate.mp e
    exact period_dvd (by omega) h
  apply Direct.covers
  intro a h f
  apply coverage _ h f
  intro p i pr pos lt
  obtain ⟨q,g,e⟩ := mark_above pr pos lt big
  exact Nat.dvd_trans e ((list_spec _ _).mp (Nat.dvd_refl _) q (mem_gate.mpr g))

theorem indep_list (nd : L.Nodup) (big : ∀ a∈L,1<a)
    (sep : ∀ a∈L, ∀ b∈L, ∀ p, Prime p → p∣a → p∣b → a=b) : Independent L := by
  induction L with
  | nil => exact trivial
  | cons a L ih =>
    obtain ⟨f,nd⟩ := List.nodup_cons.mp nd
    have pos := big a List.mem_cons_self
    have sub {x} (h : x∈L) : x∈a::L := List.mem_cons_of_mem _ h
    rw [Independent]
    refine ⟨pos,?_,ih nd (fun _ e => big _ (sub e)) (fun _ e _ h => sep _ (sub e) _ (sub h))⟩
    have h := Nat.gcd_pos_of_pos_left (lcmList L) (show 0<a by omega)
    apply Classical.byContradiction
    intro z
    obtain ⟨p,g,d⟩ := factor (show 1<Nat.gcd a (lcmList L) by omega)
    have v := Nat.dvd_trans d (Nat.gcd_dvd_left _ _)
    have y := Nat.dvd_trans d (Nat.gcd_dvd_right _ _)
    have l : lcmList L∣volume L := (list_spec _ _).mpr (fun _ h => element_divides h)
    have aux (T : List Nat) (h : p∣volume T) : ∃ b∈T, p∣b := by
      induction T with
      | nil => have := Nat.eq_one_of_dvd_one h;have := g.1;omega
      | cons b T ih =>
        rw [volume] at h
        by_cases e : p∣b
        · exact ⟨_,List.mem_cons_self,e⟩
        obtain ⟨c,w,o⟩ := ih (strip g e h)
        exact ⟨c,List.mem_cons_of_mem _ w,o⟩
    obtain ⟨b,w,u⟩ := aux L (Nat.dvd_trans y l)
    exact f ((sep a List.mem_cons_self b (sub w) p g v u).symm ▸ w)

theorem independent (nd : L.Nodup) (large : ∀ q∈L,Prime q ∧ k<q) :
    Independent (gates k++L) := by
  have ne {q} (h : q∈gates k) (v : q∈L) : False := by
    have := (mem_gate.mp h).2.1;have := (large _ v).2;omega
  have gu : (gates k).Nodup := filtered _ List.nodup_range
  have top {a p} (u : a∈L) (f : Prime p) (h : p∣a) : p=a :=
    ((large _ u).1.2 p h).resolve_left (by have := f.1;omega)
  refine indep_list (List.pairwise_append.mpr ⟨gu,nd,?_⟩) ?_ ?_
  · intro a m b n e;exact ne m (e.symm ▸ n)
  · intro q h
    rcases List.mem_append.mp h with h|h
    · have := (mem_gate.mp h).1;omega
    exact (large q h).1.1
  intro a m b h p f e d
  have aux {a b} (m : a∈gates k) (h : b∈L) (e : p∣a) (d : p∣b) : False := by
    obtain ⟨v,j,_⟩ := mem_gate.mp m
    have := Nat.le_of_dvd (by omega) e
    have := (large b h).2
    have := top h f d;omega
  rcases List.mem_append.mp m with m|m <;> rcases List.mem_append.mp h with h|h
  · exact mark_unique (mem_gate.mp m) (mem_gate.mp h) f e d
  · exact False.elim (aux m h e d)
  · exact False.elim (aux h m d e)
  exact (top m f e).symm.trans (top h f d)

end ILR.Joint.Previsit
