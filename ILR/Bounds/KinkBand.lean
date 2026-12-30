import ILR.Bounds.KinkGraph

namespace ILR.Joint.Kink.Thin
open Free
open Bridge (lcmList list_spec list_pos Fee Tiny absolute present square cube cubeRoot cube_spec
  heavy_light big_cost reduce_row absolute_bound overhead_power row_payment count_large largeRow)
open Direct (heavyFee toll wages costH bits mulbits)
open Direct.Thin (dirt gateCount free_up borders line exposure)
variable {a b c d i j k l n m x y r s t p q z u v h K P : Nat} {A B C E : Row}

/-- At fixed left length t the narrow band contains at most four
    left vectors, with no dependence on the size of the right vector. -/
def candidates (c d t : Nat) : Row :=
  (List.range 4).map fun j =>
    let r := t*c/(c+d)+1+j
    (r,t-r)

theorem narrow (lo : 0<det a b c d) (hi : (det a b c d).natAbs≤4*(d+c)) :
    (a,b)∈candidates c d (a+b) := by
  have pos := (strict_length lo).2
  have l : (a+b)*c < a*(c+d) := by
    rw [det,←Int.ofNat_mul,←Int.ofNat_mul] at lo
    rw [Nat.add_mul,Nat.mul_add a c]
    omega
  have r : a*(c+d) ≤ (a+b)*c+4*(c+d) := by
    rw [det,←Int.ofNat_mul,←Int.ofNat_mul] at hi
    rw [Nat.add_mul,Nat.mul_add a c]
    omega
  have f := (Nat.div_lt_iff_lt_mul pos).mpr l
  have g := (Nat.div_lt_iff_lt_mul pos).mp
    (Nat.lt_succ_self ((a+b)*c/(c+d)))
  rw [Nat.succ_eq_add_one] at g
  have bnd : a<((a+b)*c/(c+d))+1+4 := by
    apply Nat.lt_of_mul_lt_mul_right (a:=c+d)
    rw [Nat.add_mul]
    omega
  apply List.mem_map.mpr
  exact ⟨a-((a+b)*c/(c+d)+1),List.mem_range.mpr (by omega),
    by dsimp;congr 1 <;> omega⟩

theorem band (h0 : n≤(h+1)*(h+1)) (hh : mass A≤n) (c d : Nat) :
    ∃ C : Row, C⊆A ∧ C.length≤5*(h+1) ∧ ∀ a b, (a,b)∈A →
      0<det a b c d → (det a b c d).natAbs≤4*(d+c) → (a,b)∈C := by
  let short := (List.range (h+1)).flatMap (candidates c d)
  let keep := short.filter (fun u => A.contains u)
  have f : keep.length≤(h+1)*4 := by
    have t := List.length_filter_le (fun u => A.contains u) short
    unfold short at t
    rw [Direct.flat_size _ _ (m:=4) (by simp [candidates]),List.length_range] at t
    exact t
  have t : (largeRow A h).length ≤ h+1 :=
    Nat.le_of_mul_le_mul_right (Nat.le_trans (count_large h A) (Nat.le_trans hh h0))
      (Nat.succ_pos _)
  refine ⟨keep++largeRow A h,?_,by rw [List.length_append];omega,?_⟩
  · intro u g
    rcases List.mem_append.mp g with u|u
    · simpa using (List.mem_filter.mp u).2
    exact (List.mem_filter.mp u).1
  intro a b u lo hi
  apply List.mem_append.mpr
  by_cases l : h<a+b
  · exact .inr (List.mem_filter.mpr ⟨u,by simp [l]⟩)
  left
  exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr
    ⟨_,List.mem_range.mpr (by omega : a+b<h+1),narrow lo hi⟩,by simp [u]⟩

theorem pay_band (side : Side x y A B) (sz : mass A+mass B≤n)
    (hn : 0<n) (h0 : n≤(h+1)*(h+1)) (e : E⊆B) :
    ∃ M, 0<M ∧ M≤(n*n)^(5*(h+1)*E.length) ∧ ∀ a b c d, (a,b)∈A →
      (c,d)∈E → (det a b c d).natAbs≤4*(d+c) → (det a b c d).natAbs∣M := by
  induction E with
  | nil => exact ⟨1,by decide,by simp,by simp⟩
  | cons p E ih =>
    obtain ⟨c,d⟩ := p
    have v := e (List.mem_cons_self (a:=(c,d)))
    obtain ⟨C,sub,cnt,all⟩ := band h0 (by omega : mass A≤n) c d
    obtain ⟨R,r,b,p⟩ := row_payment (n:=n) C (fun u => absolute u (c,d))
      (fun _ h => absolute_bound side sz _ (sub h) _ v)
    obtain ⟨M,m,g,y⟩ := ih (fun _ h => e (List.mem_cons_of_mem _ h))
    refine ⟨M*R,Nat.mul_pos m r,?_,?_⟩
    · rw [List.length_cons,Nat.mul_succ,Nat.pow_add]
      exact Nat.mul_le_mul g (Nat.le_trans b (Nat.pow_le_pow_right (Nat.mul_pos hn hn) cnt))
    intro a b i j u t lim
    rcases List.mem_cons.mp t with z|z
    · cases z
      have f := cut_increasing (strict_length (side.1 _ u)).1
        (strict_length (side.2 _ v)).2 (side.1 _ u) (side.2 _ v)
      exact Nat.dvd_trans (p _ (all a b u f lim)) (Nat.dvd_mul_left _ _)
    exact Nat.dvd_trans (y _ _ _ _ u z lim) (Nat.dvd_mul_right _ _)

def stripFee (n z h : Nat) :=
  2^(3*(4*z))*(n+1)^(2*(5*(h+1)*(n/z+1)))

theorem pay_strip (side : Side x y A B) (sz : mass A+mass B≤n)
    (hn : 0<n) (h0 : n≤(h+1)*(h+1)) (hz : 0<z) :
    ∃ M, 0<M ∧ M≤stripFee n z h ∧ ∀ a b c d, (a,b)∈A →
      (c,d)∈B → (det a b c d).natAbs≤4*(d+c) → (det a b c d).natAbs∣M := by
  have zt : (largeRow B z).length≤n/z+1 := by
    have e := (Nat.le_div_iff_mul_le hz).mpr
      (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_succ z))
        (Nat.le_trans (count_large z B) (by omega : mass B≤n)))
    omega
  obtain ⟨R,r,g,p⟩ := pay_band (E:=largeRow B z) side sz hn h0
    (fun _ h => (List.mem_filter.mp h).1)
  refine ⟨period (4*z)*R,Nat.mul_pos (period_pos _) r,
    Nat.mul_le_mul (Binomial.period_le _) (Nat.le_trans g ?_),?_⟩
  · rw [Nat.pow_mul (n+1),Nat.pow_two]
    exact Nat.le_trans (Nat.pow_le_pow_left
      (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)) _)
      (Nat.pow_le_pow_right (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
        (Nat.mul_le_mul_left _ zt))
  intro a b c d u v l
  by_cases e : z<c+d
  · exact Nat.dvd_trans (p a b c d u (List.mem_filter.mpr ⟨v,by simp [e]⟩) l)
      (Nat.dvd_mul_left _ _)
  have k := (absolute_bound side sz _ u _ v).1
  exact Nat.dvd_trans (period_dvd k (show (det a b c d).natAbs≤4*z by omega))
    (Nat.dvd_mul_right _ _)

end ILR.Joint.Kink.Thin
