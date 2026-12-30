import ILR.Bounds.GraphLower
import ILR.Bounds.Exponential

namespace ILR.Joint.Bridge
open Free
variable {a b c d i j k l n m x y r s t : Nat} {A B : Row}

def cube (t : Nat) := t*t*t

theorem cube_large (n : Nat) : n < cube (n+1) := by
  have h := Nat.le_mul_of_pos_right (n+1) (show 0<n+1 by omega)
  have g := Nat.le_mul_of_pos_right ((n+1)*(n+1)) (show 0<n+1 by omega)
  unfold cube;omega

noncomputable def cubeRoot (n : Nat) := Classical.choose
  (least_exists (F:=fun k => n<cube (k+1)) n (cube_large n))

theorem cube_spec (n : Nat) : cube (cubeRoot n) ≤ n ∧ n < cube (cubeRoot n+1) := by
  obtain ⟨u,v⟩ := Classical.choose_spec
    (least_exists (F:=fun k => n<cube (k+1)) n (cube_large n))
  change n<cube (cubeRoot n+1) at u
  change ∀ m, n<cube (m+1) → cubeRoot n≤m at v
  refine ⟨?_,u⟩
  cases h : cubeRoot n with
  | zero => simp [cube]
  | succ k =>
    rw [h] at v
    exact Nat.le_of_not_lt (fun bad => Nat.not_succ_le_self k (v k bad))

def square (k : Nat) := (k+1)*(k+1)

theorem square_len (k : Nat) :
    1≤square k ∧ k≤square k ∧ k*k≤square k := by
  have h := Nat.le_mul_of_pos_right (k+1) (show 0<k+1 by omega)
  unfold square
  exact ⟨by omega,by omega,Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)⟩

theorem quotient_le (h : n < cube (k+1)) : n/(k+1) ≤ square k := by
  have g := Nat.div_mul_le_self n (k+1)
  have z : n/(k+1)*(k+1) ≤ square k*(k+1) := Nat.le_trans g (Nat.le_of_lt h)
  exact Nat.le_of_mul_le_mul_right z (show 0<k+1 by omega)

private theorem grow (u : a≤(n+1)^i) (v : b≤(n+1)^j) :
    a*b≤(n+1)^(i+j) := by rw [Nat.pow_add];exact Nat.mul_le_mul u v

private theorem relax (u : a≤(n+1)^i) (v : i≤j) :
    a≤(n+1)^j := Nat.le_trans u (Nat.pow_le_pow_right (by omega) v)

private theorem plus (hn : 0<n) (u : a≤(n+1)^i) (v : b≤(n+1)^i) :
    a+b≤(n+1)^(i+1) := by
  rw [Nat.pow_succ]
  have g := Nat.mul_le_mul_left ((n+1)^i) (show 2≤n+1 by omega)
  omega

theorem barrier_cost (hn : 0<n) : barrier n n≤(n+1)^9 := by
  have h : n+1≤(n+1)^1 := by simp
  have m := Nat.le_trans (Nat.le_succ _) h
  have sq := grow m m
  have cu := grow m sq
  have e : excess n ≤ (n+1)^5 := grow (grow h h) cu
  have t : toll n ≤ (n+1)^6 := grow
    (Nat.le_trans (by decide : 6≤2^3) (Nat.pow_le_pow_left (show 2≤n+1 by omega) _)) cu
  exact grow m (relax (plus hn (plus hn (relax sq (by decide)) e) t) (by decide : 5+1+1≤8))

theorem row_charge (hn : 0<n) (h : n < cube (k+1)) :
    edgeCost n k*mixCost n k ≤ (n+1)^(9*square k) := by
  have po : ∀ i, period i ≤ (n+1)^(3*i) :=
    fun i => Nat.le_trans (Binomial.period_le i)
      (Nat.pow_le_pow_left (show 2≤n+1 by omega) _)
  have r := quotient_le h
  have p := Nat.pow_le_pow_left (Nat.le_succ n) (n/(k+1))
  have z := grow p (po k)
  have q := grow (grow p p) (po (k*k))
  rw [← Nat.mul_pow] at q
  have := square_len k
  exact relax (grow z q) (by omega)

theorem overhead_power (sz : m≤n) (h : n < cube (k+1)) :
    overhead m k ≤ (n+1)^(4*square k) := by
  have l := quotient_le (Nat.lt_of_le_of_lt sz h)
  have a := Nat.pow_le_pow_left (Nat.le_trans sz (Nat.le_succ n)) (square k + m/(k+1))
  unfold overhead
  rw [Nat.mul_pow]
  exact relax (grow a a) (by omega)

theorem upper_power (hn : 0<n) (h : n < cube (k+1)) :
    Free.cap n n (sumCost n k (cutValue n) (edgeCost n k)) ≤
      cutValue n * (n+1)^(9*square k+13) := by
  obtain ⟨Q,pq,b,_⟩ := (cut_spec n).1 0 0 [] [] (by simp [mass]) (by simp [Side])
  have g := square_len k
  have q : 4*n ≤ (n+1)^3 := grow
    (Nat.le_trans (show 4≤2^2 by decide) (Nat.pow_le_pow_left (show 2≤n+1 by omega) _))
    (show n≤(n+1)^1 by simp)
  have t := plus hn (relax (barrier_cost hn) (by omega : 9≤9*square k+9))
    (relax (row_charge hn h) (by omega))
  have cost := relax (grow q t) (show 3+(9*square k+9+1)≤9*square k+13 by omega)
  rw [Nat.mul_comm (cutValue n)]
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ cost)
  unfold Free.cap sumCost
  rw [Nat.mul_assoc (4*n) _ (cutValue n),Nat.add_mul]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (by omega)) _)

end ILR.Joint.Bridge
