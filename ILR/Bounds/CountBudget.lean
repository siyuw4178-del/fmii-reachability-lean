import ILR.Bounds.HitPrimes

namespace ILR.Joint.Spectrum
open Free Bridge
variable {a b c d i j k l n m x y r s t p q Y : Nat} {A B : Row} {L : List Nat}

theorem cubed (hn : 0<n) (hd : 0<d) (sq : d≤n*n)
    (f : ∀ p, Prime p → p∣d → p≤n) : d∣period n ^ 3 := by
  obtain ⟨a,b,c,pa,pb,pc,u,v,w,rfl⟩ := regroup hn hd sq f
  rw [show (3:Nat)=2+1 by decide,Nat.pow_succ,Nat.mul_comm (period n^2),Nat.pow_two]
  exact Nat.mul_dvd_mul (period_dvd pa u) (Nat.mul_dvd_mul (period_dvd pb v) (period_dvd pc w))

theorem small_cover (hn : 0<n) (sz : d≤n*n)
    (allpos : ∀ d∈L, 0<d) (e : d∈L) (f : d≤Y) :
    d ∣ volume (hits n Y L) * period n ^ 3 := by
  have hd := allpos _ e
  by_cases z : ∀ p, Prime p → p∣d → p≤n
  · exact Nat.dvd_trans (cubed hn hd sz z) (Nat.dvd_mul_left _ _)
  have : ∃ p, Prime p ∧ p∣d ∧ n<p := Classical.byContradiction
    (fun g => z (fun p v u => Nat.le_of_not_lt (fun w => g ⟨p,v,u,w⟩)))
  obtain ⟨p,v,dv,g⟩ := this
  have h : p∣volume (hits n Y L) := element_divides (record ⟨g,v,d,e,f,dv⟩ allpos)
  obtain ⟨b,r⟩ := dv
  have le : b≤n := by
    apply Nat.le_of_mul_le_mul_left _ hn
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt g)) (r ▸ sz)
  have pos : 0<b := Nat.pos_of_dvd_of_pos (by rw [r];exact Nat.dvd_mul_left _ _) hd
  rw [r,Nat.pow_succ]
  exact Nat.mul_dvd_mul h (Nat.dvd_trans (period_dvd pos le) (Nat.dvd_mul_left _ _))

theorem big_cover (Y : Nat) (l : L.sum≤n) (hp : ∀ d∈L, 0<d) :
    ∃ M j, 0<M ∧ j*(Y+1)≤L.sum ∧ M≤n^j ∧ ∀ d∈L, Y<d → d∣M := by
  induction L with
  | nil => exact ⟨1,0,by decide,by simp,by simp,by simp⟩
  | cons p L ih =>
    rw [List.sum_cons] at l ⊢
    obtain ⟨M,j,a,b,t,h⟩ := ih (by omega) (fun _ m => hp _ (List.mem_cons_of_mem _ m))
    have pos := hp _ List.mem_cons_self
    by_cases z : Y<p
    · refine ⟨M*p,j+1,Nat.mul_pos a pos,?_,?_,?_⟩
      · rw [Nat.succ_mul];omega
      · rw [Nat.pow_succ];exact Nat.mul_le_mul t (by omega)
      intro d e g
      rcases List.mem_cons.mp e with rfl|e
      · exact Nat.dvd_mul_left _ _
      exact Nat.dvd_trans (h d e g) (Nat.dvd_mul_right _ _)
    refine ⟨M,j,a,by omega,t,?_⟩
    intro d e g
    rcases List.mem_cons.mp e with rfl|e
    · contradiction
    exact h _ e g

theorem below_sum (h : d∈L) : d≤L.sum := by
  induction L with
  | nil => contradiction
  | cons p L ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl|g
    · omega
    have := ih g;omega

theorem upper_count (hn : 0<n) (hy : 0<Y) :
    cutValue n ≤ (Y^(count n Y) * period n ^ 3) * (n*n)^(n*n/(4*(Y+1))) := by
  apply (cut_spec n).2
  intro x y A B cost side
  let L := allDets A B
  have pos : ∀ d∈L, 0<d := det_positive side
  have sz : L.sum≤n*n/4 := Nat.le_trans (det_budget A B) (square_cost cost)
  obtain ⟨M,j,p,q,u,v⟩ := big_cover Y sz pos
  have f := range_vol n Y L
  have g : 0<volume (hits n Y L) := Nat.lt_of_lt_of_le (Nat.pow_pos hn) f.1
  have big : j ≤ n*n/(4*(Y+1)) := by
    rw [← Nat.div_div_eq_div_mul]
    exact (Nat.le_div_iff_mul_le (Nat.succ_pos Y)).mpr (Nat.le_trans q sz)
  have t : volume (hits n Y L) ≤ Y^(count n Y) :=
    Nat.le_trans f.2 (Nat.pow_le_pow_right hy ((count_spec n Y).1 _ _ _ _ cost side))
  have a := Nat.mul_le_mul t (Nat.le_refl (period n ^ 3))
  have b := Nat.le_trans u (Nat.le_trans (Nat.pow_le_pow_left (show n*n/4≤n*n by omega) j)
    (Nat.pow_le_pow_right (Nat.mul_pos hn hn) big))
  refine ⟨_,Nat.mul_pos (Nat.mul_pos g (Nat.pow_pos (period_pos n))) p,Nat.mul_le_mul a b,?_⟩
  apply bind_cross side
  intro d e
  by_cases z : Y<d
  · exact Nat.dvd_trans (v _ e z) (Nat.dvd_mul_left _ _)
  have := below_sum (L:=L) e
  exact Nat.dvd_trans (small_cover hn (by omega) pos e (by omega)) (Nat.dvd_mul_right _ _)

end ILR.Joint.Spectrum
