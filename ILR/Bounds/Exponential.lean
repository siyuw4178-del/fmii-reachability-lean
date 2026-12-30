import ILR.Bounds.Pascal

namespace ILR.Joint.Free
variable {n t k r h p q a b c d : Nat}

/-- A transparent, executable floor square root, with no external library. -/
def root : Nat → Nat
  | 0 => 0
  | n+1 =>
    let x := root n
    if (x+1)*(x+1) ≤ n+1 then x+1 else x

theorem root_spec (n : Nat) :
    root n * root n ≤ n ∧ n < (root n+1)*(root n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [root]
    split
    · constructor
      · assumption
      rw [Nat.succ_mul,Nat.mul_succ]
      omega
    · omega

theorem root_mono (l : a≤b) : root a≤root b := by
  by_cases z : root a ≤ root b
  · exact z
  have le : root b+1 ≤ root a := by omega
  have := Nat.mul_le_mul le le
  have := (root_spec a).1
  have := (root_spec b).2
  omega

theorem width_le (hn : 0<n) : n.log2+1≤n :=
  (Nat.log2_lt (Nat.ne_of_gt hn)).mpr Nat.lt_two_pow_self

/-- r=⌊√log₂ n⌋+1. In particular, 2^(r*r) > n. -/
def width (n : Nat) := root (Nat.log2 n)+1

theorem width_spec (hn : 0<n) : 0<width n ∧
    width n ≤ root n + 1 ∧ n<2^(width n * width n) ∧
    (width n-1)*(width n-1)≤n.log2 := by
  have le := width_le hn
  have := root_mono (show n.log2 ≤ n by omega)
  have g := root_spec n.log2
  have := (Nat.log2_lt (Nat.ne_of_gt hn)).mp g.2
  unfold width; rw [Nat.add_sub_cancel];omega

theorem add_pow (u : a≤2^p) (v : b≤2^p) : a+b≤2^(p+1) := by
  rw [Nat.pow_succ];omega

theorem mul_pow (u : a≤2^p) (v : b≤2^q) : a*b≤2^(p+q) := by
  rw [Nat.pow_add];exact Nat.mul_le_mul u v

theorem lift_pow (u : a≤2^p) (z : p≤q) : a ≤ 2^q :=
  Nat.le_trans u (Nat.pow_le_pow_right (by decide) z)

theorem raised (u : a≤2^p) (b : Nat) : a^b ≤ 2^(p*b) := by
  rw [Nat.pow_mul];exact Nat.pow_le_pow_left u b

theorem narrow (size : n≤2^(r*r)) (le : r≤k+1) :
    n^(n/(k+1)) ≤ 2^(r*n) := by
  apply lift_pow (raised size _)
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  exact Nat.le_trans (Nat.mul_le_mul_right _ le) (Nat.mul_div_le _ _)

theorem wide (hn : 0<n) (size : n≤2^(r*r)) :
    n^(n*n/(4*(r*n+1))) ≤ 2^(r*n) := by
  apply lift_pow (raised size _)
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  apply Nat.le_of_mul_le_mul_right _ hn
  rw [Nat.mul_right_comm]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (show r*n ≤ 4*(r*n+1) by omega))
    (Nat.mul_div_le _ _)

theorem log_cost (hn : 0<n) (hr : 0<r) (size : n≤2^(r*r))
    (le : r≤k+1) (sk : k*k≤n) :
    sumCost n k (truncCost n (r*n)) (edgeCost n k) ≤ 2^(14*(r*n)) := by
  have lk : k≤n := by
    by_cases z : k=0
    · omega
    exact Nat.le_trans (Nat.le_mul_of_pos_right _ (by omega)) sk
  have sn := Nat.le_mul_of_pos_left n hr
  have narrow' := narrow size le
  have thin : edgeCost n k ≤ 2^(4*(r*n)) := by
    exact lift_pow (mul_pow narrow' (Binomial.period_le k)) (by omega)
  have mixed : mixCost n k ≤ 2^(5*(r*n)) := by
    unfold mixCost
    rw [Nat.mul_pow]
    exact lift_pow (mul_pow (mul_pow narrow' narrow') (Binomial.period_le _)) (by omega)
  have wide' := wide hn size
  have split : truncCost n (r*n) ≤ 2^(5*(r*n)) := by
    unfold truncCost
    rw [Nat.mul_pow]
    exact lift_pow (mul_pow (mul_pow wide' wide') (Binomial.period_le _)) (by omega)
  exact lift_pow (mul_pow (mul_pow thin mixed) split) (by omega)

theorem barrier_pow (hn : 0<n) (hr : 0<r) : barrier n n ≤ 2^(9*(r*n)) := by
  have sn := Nat.le_mul_of_pos_left n hr
  have u : n+1≤2^(r*n) := Nat.le_trans (Nat.succ_le_of_lt Nat.lt_two_pow_self)
    (Nat.pow_le_pow_right (by decide) sn)
  have v := Nat.le_trans (Nat.le_succ n) u
  have sq := mul_pow v v
  have cube := mul_pow v sq
  have e : excess n ≤ 2^(6*(r*n)) :=
    lift_pow (mul_pow (mul_pow u u) cube) (by omega)
  have t : toll n ≤ 2^(7*(r*n)) :=
    lift_pow (mul_pow (show 6≤2^3 by decide) cube) (by omega)
  have s := add_pow (lift_pow sq (show r*n+r*n ≤ 6*(r*n) by omega)) e
  have total := add_pow (lift_pow s (show 6*(r*n)+1 ≤ 7*(r*n) by omega)) t
  exact lift_pow (mul_pow v total) (by omega)

/-- Absolute bound with no remaining scale parameters or unknown extremum. -/
def exponential (n : Nat) := 2^(18 * (width n * n))

theorem finite_pow (hn : 0<n) :
    finiteLimit n n (root n) (root n) (width n*n) ≤ exponential n := by
  obtain ⟨hr,le,size,_⟩ := width_spec hn
  have sn := Nat.le_mul_of_pos_left n hr
  have rest := log_cost hn hr (Nat.le_of_lt size) le (root_spec n).1
  have room := add_pow (lift_pow (barrier_pow hn hr)
    (show 9*(width n*n)≤14*(width n*n) by omega)) rest
  have v := lift_pow (show n≤2^n from Nat.le_of_lt Nat.lt_two_pow_self) sn
  exact lift_pow (mul_pow (mul_pow (show 4≤2^2 by decide) v) room) (by omega)

theorem extend_coverage {m : Nat} {G : Graph n} {U : Inputs n m}
    (h : IsReachableIn G U p) (l : p≤q) : IsReachableIn G U q := by
  refine ⟨Nat.lt_of_lt_of_le h.1 l,?_⟩
  intro s
  obtain ⟨v,i,j,f,g,w⟩ := h.2 s
  exact ⟨v,⟨i.val,by omega⟩,⟨j.val,by omega⟩,f,Nat.le_trans g l,w⟩

theorem exponential_iff {m : Nat} (hn : 0<n) (G : Graph n) (U : Inputs n m) :
    LocallyReachable G U ↔ IsReachableIn G U (exponential n) :=
  ⟨fun h => extend_coverage ((finite_all hn G U _ _ _).mp h) (finite_pow hn),
    fun h => ⟨_,h⟩⟩

end ILR.Joint.Free
