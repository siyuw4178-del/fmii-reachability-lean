import ILR.Bounds.CubeLoss

namespace ILR.Joint.Bridge
open Free
variable {a b c d i j k l n m x y r s t : Nat} {A B : Row}

theorem central_floor (k : Nat) : 2^k ≤ Binomial.choose k k := by
  induction k with
  | zero => simp [Binomial.choose]
  | succ k h =>
    rw [Nat.pow_succ,Binomial.choose]
    have L : Binomial.choose k k ≤ Binomial.choose k (k+1) := by
      cases k with
      | zero => simp [Binomial.choose]
      | succ k => rw [Binomial.choose.eq_3 k (k+1)];omega
    have R : Binomial.choose k k ≤ Binomial.choose (k+1) k := by
      cases k with
      | zero => simp [Binomial.choose]
      | succ k => rw [Binomial.choose.eq_3 (k+1) k];omega
    omega

theorem period_ge (h : k+k+1≤n) : 2^k≤period n := by
  have hd := Binomial.denom_dvd k k h
  have hc : Binomial.choose k k∣Binomial.denom k k := Nat.dvd_mul_left _ _
  exact Nat.le_trans (central_floor k) (Nat.le_of_dvd (period_pos n) (Nat.dvd_trans hc hd))

def vertical (k : Nat) := (List.range k).map (fun i => (i+1,1))
def horizontal (k : Nat) := (List.range k).map (fun i => (i,k))

theorem total_mass (A : Row) (h : ∀ u∈A, u.1+u.2 ≤ k) :
    mass A ≤ A.length*k := by
  induction A with
  | nil => simp [mass]
  | cons p A ih =>
    have z := ih (fun _ e => h _ (List.mem_cons_of_mem _ e))
    have := h _ List.mem_cons_self
    have : mass (p::A) = p.1+p.2+mass A := by simp [mass]
    rw [this,List.length_cons,Nat.succ_mul];omega

theorem square_mass (k : Nat) :
    mass (vertical k) + mass (horizontal k) ≤ 4*(k*k) := by
  have u := total_mass (vertical k) (k:=2*k) (by
    intro t h;obtain ⟨i,e,rfl⟩ := List.mem_map.mp h
    have := List.mem_range.mp e;dsimp;omega)
  have v := total_mass (horizontal k) (k:=2*k) (by
    intro t h;obtain ⟨i,e,rfl⟩ := List.mem_map.mp h
    have := List.mem_range.mp e;dsimp;omega)
  simp only [vertical,horizontal,List.length_map,List.length_range,Nat.mul_left_comm k 2] at u v
  unfold vertical horizontal;omega

theorem square_side (k : Nat) : Side k (k+1) (vertical k) (horizontal k) := by
  constructor
  · intro t h;obtain ⟨i,e,rfl⟩ := List.mem_map.mp h
    simp only [det,← Int.ofNat_mul,Nat.succ_mul,Nat.one_mul];omega
  intro t h;obtain ⟨i,e,rfl⟩ := List.mem_map.mp h
  have := List.mem_range.mp e
  have le := Nat.mul_le_mul_left k (show i+1≤k by omega)
  rw [Nat.mul_succ] at le
  simp only [det,← Int.ofNat_mul,Nat.succ_mul];omega

theorem fill_square (hk : 0<k) (p : 0<i) (e : i≤k*k) :
    ∃ a b, (a,1)∈vertical k ∧ (b,k)∈horizontal k ∧ det a 1 b k = i := by
  let z := i-1
  have u : z/k<k := (Nat.div_lt_iff_lt_mul hk).mpr (by unfold z;omega)
  have l := Nat.mod_lt z hk
  have f := Nat.mod_add_div z k
  let r := k-(z%k+1)
  have lt : r<k := by unfold r;omega
  refine ⟨z/k+1,r,List.mem_map.mpr ⟨z/k,List.mem_range.mpr u,rfl⟩,
    List.mem_map.mpr ⟨r,List.mem_range.mpr lt,rfl⟩,?_⟩
  unfold det
  rw [← Int.ofNat_mul,← Int.ofNat_mul,Nat.succ_mul,Nat.mul_comm (z/k),Nat.one_mul]
  have : z+1=i := by unfold z;omega
  unfold r;omega

theorem period_square (hk : 0<k) (e : 4*(k*k)≤n) : period (k*k)≤cutValue n := by
  obtain ⟨M,p,b,g⟩ := (cut_spec n).1 _ _ _ _ (Nat.le_trans (square_mass k) e) (square_side k)
  apply Nat.le_trans _ b
  apply Nat.le_of_dvd p
  apply Binomial.covers
  intro i u v
  obtain ⟨a,b,t,s,e⟩ := fill_square hk u v
  have := g _ _ _ _ t s
  rw [e] at this;exact Int.ofNat_dvd.mp this

theorem cut_pos (n : Nat) : 0<cutValue n := by
  obtain ⟨_,p,b,_⟩ := (cut_spec n).1 0 0 [] [] (by simp [mass]) (by simp [Side]);omega

theorem cut_floor (n : Nat) : 2^(n/32) ≤ cutValue n := by
  by_cases h : n<32
  · rw [Nat.div_eq_of_lt h,Nat.pow_zero];exact cut_pos n
  let k := root (n/4)
  have g : k*k≤n/4 ∧ n/4 < (k+1)*(k+1) := root_spec _
  have hk : 0<k := by
    by_cases q : k=0
    · simp [q] at g;omega
    omega
  have sq := Nat.mul_le_mul (show k+1≤2*k by omega) (show k+1≤2*k by omega)
  rw [Nat.mul_mul_mul_comm,Nat.mul_assoc] at sq
  apply Nat.le_trans _ (period_square hk (by omega))
  apply period_ge;omega

end ILR.Joint.Bridge
