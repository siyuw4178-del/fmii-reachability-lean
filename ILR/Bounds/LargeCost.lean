import ILR.Bounds.ChunkGrid

namespace ILR.Joint.Bridge
open Free
variable {a b c d i j k l n m x y r s t : Nat} {A B : Row}

variable {f : Nat × Nat → Nat × Nat → Nat} {C D : Row} {K H p q : Nat}

theorem charge_line (A : Row) (B : Row) (h : ∀ u∈A, ∀ v∈B, 0<f u v ∧ f u v≤n*n) :
    Fee f A B ((n*n)^(B.length*A.length)) := by
  induction A with
  | nil => exact ⟨1,by decide,by simp,by simp⟩
  | cons p A ih =>
    have g := ih (fun _ a => h _ (List.mem_cons_of_mem _ a))
    have g' : Fee f [p] B ((n*n)^B.length) := by
      obtain ⟨M,u,z,b⟩ := row_payment B (f p) (h p List.mem_cons_self)
      refine ⟨M,u,z,?_⟩
      intro t ht
      have : t=p := by simpa using ht
      rw [this];exact b
    rw [List.length_cons,Nat.mul_succ,Nat.pow_add,Nat.mul_comm ((n*n)^(B.length*A.length))]
    exact g'.join g (by simp)

theorem big_cost (h : ∀ u∈A, ∀ v∈B, 0<f u v ∧ f u v≤n*n)
    (hn : 0<n) (rle : mass A≤(r+1)*q) (len : mass B≤n) (k : Nat) (hk : n<cube (k+1)) :
    Fee f (largeRow A q) B ((n+1)^(4*(r+1)*square k)) := by
  obtain ⟨C,bc,cb,z⟩ := reduce_row k len
  obtain ⟨M,pos,le,pay⟩ := charge_line (largeRow A q) C
    (f:=f) (n:=n) (fun _ g _ e => h _ (List.mem_filter.mp g).1 _ (cb e))
  have cnt : (largeRow A q).length≤r+1 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<q+1 by omega)
    exact Nat.le_trans (count_large _ _) (Nat.le_trans rle (Nat.mul_le_mul_left _ (by omega)))
  have lhs : C.length ≤ 2*square k := by
    have u := quotient_le hk
    unfold square at *
    omega
  have exp := Nat.mul_le_mul lhs cnt
  have room : 2*(C.length*(largeRow A q).length) ≤ 4*(r+1)*square k := by
    rw [Nat.mul_right_comm 4,Nat.mul_assoc 4]
    rw [Nat.mul_assoc 2] at exp
    omega
  refine ⟨M,pos,?_,fun _ e _ g => pay _ e _ (bc g)⟩
  apply Nat.le_trans le
  rw [Nat.mul_pow, ← Nat.pow_add]
  exact Nat.le_trans (Nat.pow_le_pow_left (Nat.le_succ _) _)
    (Nat.pow_le_pow_right (by omega) (by omega))

theorem heavy_light (A : Row) (q : Nat) :
    ∃ C, C⊆A ∧ A⊆largeRow A q++C ∧ Tiny C q ∧ mass C≤mass A := by
  let C := A.filter (fun u => decide (u.1+u.2≤q))
  refine ⟨C,fun _ e => (List.mem_filter.mp e).1,?_,?_,?_⟩
  · intro p h
    by_cases b : q<p.1+p.2
    · exact List.mem_append.mpr (.inl (List.mem_filter.mpr ⟨h,by simp [b]⟩))
    exact List.mem_append.mpr (.inr (List.mem_filter.mpr ⟨h,by simp;omega⟩))
  · intro p z
    exact of_decide_eq_true (List.mem_filter.mp z).2
  unfold C
  induction A with
  | nil => simp
  | cons p A ih =>
    rw [List.filter_cons]
    split
    · simpa [mass] using ih
    exact Nat.le_trans ih (by simp [mass])

def absolute (u v : Nat × Nat) := (det u.1 u.2 v.1 v.2).natAbs

theorem absolute_bound (h : Side x y A B) (l : mass A+mass B≤n) :
    ∀ u∈A, ∀ v∈B, 0<absolute u v ∧ absolute u v≤n*n := by
  rintro ⟨a,b⟩ f ⟨c,d⟩ g
  have pos := cut_increasing (strict_length (h.1 _ f)).1 (strict_length (h.2 _ g)).2
    (h.1 _ f) (h.2 _ g)
  have := mass_ge f;have := mass_ge g
  have t := Nat.mul_le_mul (show a≤n by omega) (show d≤n by omega)
  simp only [absolute,det,← Int.ofNat_mul] at pos ⊢
  omega

theorem small_cost (h : Side x y A B) (l : mass A+mass B≤m) : Fee absolute A B (cutValue m) := by
  obtain ⟨M,p,b,t⟩ := (cut_spec m).1 x y A B l h
  refine ⟨M,p,b,?_⟩
  rintro ⟨a,b⟩ f ⟨c,d⟩ g
  exact Int.natAbs_dvd_natAbs.mpr (t _ _ _ _ f g)

end ILR.Joint.Bridge
