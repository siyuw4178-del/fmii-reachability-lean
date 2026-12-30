import ILR.Bounds.LargeCost

namespace ILR.Joint.Bridge
open Free
variable {a b c d i j k l n m x y r s t : Nat} {A B : Row}

variable {p q : Nat}

theorem change_scale (hn : 0<n) (fits : n≤(r+1)*q) (small : 4*q≤m)
    (hk : n<cube (k+1)) :
    cutValue n ≤ cutValue m ^ ((r+1)*(r+1)) * (n+1)^(8*(r+1)*square k) := by
  apply (cut_spec n).2
  intro x y A B cost side
  obtain ⟨C,ca,ca',tc,lc⟩ := heavy_light A q
  obtain ⟨D,db,db',td,ld⟩ := heavy_light B q
  have fee := absolute_bound side cost
  have left := big_cost (q:=q) (r:=r) fee hn (by omega) (by omega) k hk
  have right := big_cost (q:=q) (r:=r) (f:=fun v u => absolute u v)
    (A:=B) (B:=C) (fun _ e _ g => fee _ (ca g) _ e) hn (by omega) (by omega) k hk
  have block : Fee absolute C D (cutValue m^((r+1)*(r+1))) := by
    apply patch_grid tc td (cut_pos m) (by omega) (by omega)
    intro U V z w f
    exact small_cost ⟨fun _ u => side.1 _ (ca (z u)),fun _ v => side.2 _ (db (w v))⟩ (by omega)
  have onB : Fee absolute C B _ := (right.join block.flip db').flip
  obtain ⟨P,hp,le,pay⟩ := left.join onB ca'
  refine ⟨P,hp,?_,?_⟩
  · rw [← Nat.mul_assoc,← Nat.pow_add,Nat.mul_comm] at le
    have eq : 8*(r+1)*square k = 4*(r+1)*square k+4*(r+1)*square k := by
      rw [Nat.mul_assoc 8,Nat.mul_assoc 4];omega
    rwa [eq]
  intro a b c d h g
  exact Int.natAbs_dvd_natAbs.mp (pay _ h _ g)

set_option exponentiation.threshold 7000 in
theorem shrink (hn : 6400≤n) (hk : n<cube (k+1)) :
    cutValue n ≤ cutValue ((n+4)/20) ^ (81*81) * (n+1)^(648*square k) :=
  change_scale (r:=80) (q:=n/80) (by omega) (by omega) (by omega) hk

theorem log_room (n : Nat) : n≤2^(2*(root n+1)) := by
  have m : root n+1 ≤ 2^(root n+1) := Nat.le_of_lt Nat.lt_two_pow_self
  rw [Nat.two_mul,Nat.pow_add]
  exact Nat.le_trans (Nat.le_of_lt (root_spec n).2) (Nat.mul_le_mul m m)

theorem n_as_power (hk : n<cube (k+1)) :
    n+1≤2^(6*(root (k+1)+1)) := by
  have v := log_room (k+1)
  have t := mul_pow (mul_pow v v) v
  exact lift_pow (Nat.le_trans (show n+1≤cube (k+1) by omega) t) (by omega)

theorem volume (hk : 1≤k) (l : cube k≤n) : k*square k ≤ 4*n := by
  have b := Nat.mul_le_mul (show k+1≤2*k by omega) (show k+1≤2*k by omega)
  rw [Nat.mul_mul_mul_comm] at b
  have u := Nat.mul_le_mul_left k b
  rw [Nat.mul_left_comm k (2*2),← Nat.mul_assoc k k k] at u
  exact Nat.le_trans u (Nat.mul_le_mul_left 4 l)

theorem absorb (l : cube k≤n) (h : n<cube (k+1)) (a : Nat)
    (big : (1536*a+1)*(1536*a+1)≤k) :
    (n+1)^(a*square k) ≤ cutValue n := by
  have d : 1≤k := Nat.le_trans (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) big
  let r := root (k+1)
  have le : 1536*a+1≤r := by
    have := root_spec (k+1)
    by_cases z : 1536*a+1≤r
    · exact z
    have v := Nat.mul_le_mul (show r+1≤1536*a+1 by omega) (show r+1≤1536*a+1 by omega)
    unfold r at v;omega
  have L : 1536*a*(r+1) ≤ k := by
    have v := Nat.mul_le_mul_right (r+1) le
    have g : r*r≤k+1 := (root_spec _).1
    rw [Nat.mul_succ (1536*a+1),Nat.succ_mul  (1536*a),Nat.mul_succ r] at v
    rw [Nat.mul_succ]
    omega
  have u := Nat.mul_le_mul_right (square k) L
  have v := Nat.le_trans u (volume d l)
  have cost : 6*(r+1)*(a*square k) ≤ n/32 := by
    rw [Nat.mul_assoc 1536,Nat.mul_comm a,Nat.mul_assoc 1536] at v
    rw [Nat.mul_assoc 6,← Nat.mul_assoc (r+1)]
    omega
  exact Nat.le_trans (lift_pow (raised (n_as_power h) _) cost) (cut_floor _)

end ILR.Joint.Bridge
