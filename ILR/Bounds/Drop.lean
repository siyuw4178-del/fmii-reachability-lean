import ILR.Bounds.CommonRow

namespace ILR.Joint.Volume
open Free Spectrum
variable {a b c d i j k l n m x y r s t p q Y : Nat} {A B : Row} {L S : List Nat}

theorem Clean.tight17 (h : Clean 17 Y A B L) (e : L.length=2) :
    L.sum ≤ 47 ∧ (allDets A B).sum≤47 ∧
      ∃ k, 5≤k ∧ k≤9 ∧ ∀ d∈allDets A B, k∣d+1 := by
  have g := h.prime_sum 23
  rw [show deficit 23 (smallPrimes 17 23) = 4 by decide] at g
  have ll : 42≤L.sum := by omega
  obtain ⟨_,cost,_⟩ := h.capacity
  have u : Yc A+X B≤3 := by
    apply Nat.le_of_not_lt
    intro z
    have d : 17-(Yc A+X B)≤13 := by omega
    have := Nat.mul_le_mul d d;omega
  obtain ⟨l,v,w,b,c⟩ := h.costs
  obtain ⟨a',b',f,s⟩ := shape_two (by omega : 2≤A.length*B.length) v w u
  have ub := Nat.le_trans (by omega : 2≤A.length*B.length) (Nat.mul_le_mul v w)
  have bm : X A + Yc B ≤ 14 := by omega
  have hi := square_cost bm
  have low : 44≤X A * Yc B := by omega
  obtain ⟨k,r,d⟩ := h.factor_row a' b' s
  obtain ⟨x,y,side⟩ := h.cut
  have := (det_sum side).2
  refine ⟨by omega,by omega,k,?_,?_,d⟩
  all_goals
    have := mid low bm
    have := mid (a:=Yc B) (b:=X A) (by rw [Nat.mul_comm];exact low) (by omega)
    omega

theorem small_pair (pa : 17<p) (pr : Prime p) (sz : p+18≤47) :
    p=19 ∨ p=23 ∨ p=29 := by
  have z : p ∈ smallPrimes 17 30 := List.mem_filter.mpr
    ⟨List.mem_range.mpr (by omega),by simp [pa,test_iff.mpr pr]⟩
  rw [show smallPrimes 17 30=[19,23,29] by decide] at z
  simpa using z

theorem label17 (pa : 17<p) (pr : Prime p) (sz : p+19≤47)
    (dv : p∣d) (s : 0<d) (t : d≤47)
    (g : 5≤k) (b : k≤9) (q : k∣d+1) : p=if k=5 then 19 else 23 := by
  have e : p=19 ∨ p=23 := by have := small_pair pa pr (by omega);omega
  have h : k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl <;> rcases e with rfl|rfl <;> simp <;> omega

theorem upper17 : count 17 Y < 2 := by
  apply Nat.lt_of_not_ge
  intro e
  obtain ⟨A,B,L,h,t⟩ := clean_at e
  obtain ⟨a,b,k,g,v,c⟩ := h.tight17 t
  obtain ⟨x,y,cut⟩ := h.cut
  have z : ∀ p∈L, 19≤p := by
    intro p l
    obtain ⟨pa,pr,_⟩ := h.contain p l
    by_cases e : p=18
    · subst p
      have f := test_iff.mpr pr
      have : primeTest 18=false := by decide
      simp [this] at f
    omega
  have f : ∀ p∈L, p+19≤47 → p=if k=5 then 19 else 23 := by
    intro p l s
    obtain ⟨pa,pr,d,m,_,dv⟩ := h.contain p l
    exact label17 pa pr s dv (det_positive cut _ m)
      (Nat.le_trans (below_sum m) b) g v (c _ m)
  match L with
  | [] => contradiction
  | p::[] => simp at t
  | p::q::L =>
    rw [List.sum_cons,List.sum_cons] at a
    have l : q∈p::q::L := List.mem_cons_of_mem _ List.mem_cons_self
    have := z p List.mem_cons_self
    have := z q l
    have u := f p List.mem_cons_self (by omega)
    have w := f q l (by omega)
    exact (List.nodup_cons.mp h.distinct).1 (List.mem_cons.mpr (.inl (u.trans w.symm)))

theorem example17 : count 17 48 = 1 := by
  have a := upper17 (Y:=48)
  have g : 1≤count 17 48 := lower_list 1 1 [(2,1)] [(1,12)] [23]
    (by decide) (by simp [Side,det]) (by decide) (by decide)
  omega

end ILR.Joint.Volume
