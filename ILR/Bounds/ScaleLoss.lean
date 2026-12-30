import ILR.Bounds.Shrink

namespace ILR.Joint.Bridge
open Free
variable {a b c d i j k l n m x y r s t : Nat} {A B : Row}

def threshold (a : Nat) := cube ((1536*a+1)*(1536*a+1))

theorem absorb_large (a : Nat) (h : threshold a ≤ n) :
    (n+1)^(a*square (cubeRoot n)) ≤ cutValue n := by
  have g := cube_spec n
  apply absorb g.1 g.2 a
  apply Nat.le_of_not_lt
  intro lt
  let m := (1536*a+1)*(1536*a+1)
  have le : cubeRoot n+1≤m := lt
  have c : cube (cubeRoot n+1) ≤ cube m := Nat.mul_le_mul (Nat.mul_le_mul le le) le
  exact Nat.not_lt_of_le (Nat.le_trans c h) g.2

def loss (r : Nat) := 4*r+648

set_option exponentiation.threshold 7000 in
theorem scale_lower (n k : Nat) (hk : n<cube (k+1)) (hn : 6400≤n)
    (h : cutValue ((n+4)/20) ≤ m*overhead ((n+4)/20) k) :
    cutValue n ≤ m^(81*81) * (n+1)^(loss (81*81)*square k) := by
  have z := Nat.le_trans h (Nat.mul_le_mul_left m (overhead_power (by omega) hk))
  have r := Nat.le_trans (shrink hn hk)
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left z _))
  rw [Nat.mul_pow,← Nat.pow_mul,Nat.mul_assoc,← Nat.pow_add] at r
  unfold loss
  rw [Nat.add_mul,Nat.mul_right_comm 4]
  exact r

theorem bridge_cancel (r : Nat) (p : 0<n)
    (h : n≤m^r*a) (f : a*a≤n) : n≤m^(r+r) := by
  have u := Nat.mul_le_mul h h
  rw [Nat.mul_mul_mul_comm,← Nat.pow_add] at u
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans u (Nat.mul_le_mul_left _ f)) p

theorem top_absorb (hn : 0<n) (h : threshold 22≤n)
    (f : m≤Free.cap n n (sumCost n (cubeRoot n) (cutValue n) (edgeCost n (cubeRoot n)))) :
    m≤cutValue n * cutValue n := by
  apply Nat.le_trans (Nat.le_trans f (upper_power hn (cube_spec n).2))
  apply Nat.mul_le_mul_left
  have := square_len (cubeRoot n)
  exact Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega : 9*square (cubeRoot n)+13≤22*square (cubeRoot n)))
    (absorb_large 22 h)

theorem bottom_absorb (hn : 6400≤n) (h : threshold (2*loss (81*81))≤n)
    (f : cutValue ((n+4)/20) ≤ m*overhead ((n+4)/20) (cubeRoot n)) :
    cutValue n ≤ m^(81*81+81*81) := by
  apply bridge_cancel _ (cut_pos _) (scale_lower n _ (cube_spec n).2 hn f)
  rw [← Nat.pow_add, ← Nat.two_mul,← Nat.mul_assoc]
  exact absorb_large _ h

end ILR.Joint.Bridge
