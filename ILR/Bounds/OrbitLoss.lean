import ILR.Bounds.OrbitBudget

namespace ILR.Joint.Direct
open Free
open Bridge (lcmList list_spec list_pos Fee Tiny absolute present square cube cubeRoot cube_spec
  heavy_light big_cost reduce_row absolute_bound overhead_power)
open Spectrum (Prime)
variable {a b c d i j k l n m x y r s t p q z Y K H0 : Nat} {A B C D' E : Row}
  {f : Nat × Nat → Nat × Nat → Nat}

def bits (n : Nat) := n.log2+1
def maskCount (n : Nat) := 4*bits n+1
def extra (n z : Nat) := reserve (maskCount n) z
def copies (n z : Nat) := n/(8*extra n z)
def radius (n r : Nat) := 5*(width n*n)/r+1
def costH (n s j : Nat) := bits n*(4*(s+1)*square j)
def costS (n z j : Nat) := bits n*(4*square j)+3*z*3
noncomputable def loss (n z : Nat) :=
  (costH n (n/z) (cubeRoot n)+costH n (n/z) (cubeRoot n))+
  ((costS n z (cubeRoot n)+costS n z (cubeRoot n))+radius n (copies n z))

theorem mulbits {X Y i j : Nat} (a : X≤2^i) (b : Y≤2^j) : X*Y≤2^(i+j) := by
  rw [Nat.pow_add];exact Nat.mul_le_mul a b

theorem toll (n t : Nat) : (n+1)^t ≤ 2^(bits n*t) := by
  rw [Nat.pow_mul]
  exact Nat.pow_le_pow_left Nat.lt_log2_self _

theorem small_bits (n z j K : Nat) : smallFee n z j K ≤ K*2^costS n z j := by
  rw [smallFee,Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  exact mulbits (toll _ _) (by rw [Nat.pow_mul];exact Nat.pow_le_pow_left (Binomial.period_le z) _)

theorem mask_count (n : Nat) : n*n≤period (maskCount n) := by
  have h : n≤2^bits n := Nat.le_of_lt Nat.lt_log2_self
  exact Nat.le_trans (mulbits h h) (Bridge.period_ge (by unfold maskCount;omega))

theorem ceil (hz : 0<z) (n : Nat) : n≤(n/z+1)*z := by
  have := Nat.mod_lt n hz
  have e := Nat.mod_add_div n z
  rw [Nat.succ_mul,Nat.mul_comm (n/z)]
  omega

theorem fit_blocks (hz : 0<z) (safe : 10*extra n z≤n) :
    0<copies n z ∧ 2*((copies n z+1)*(2*extra n z))+extra n z≤n := by
  have p : 0<extra n z := Nat.mul_pos (by omega) (by omega)
  have v : 0<8*extra n z := by omega
  have u : 1≤n/(8*extra n z) := (Nat.le_div_iff_mul_le v).mpr (by omega)
  have g := Nat.div_mul_le_self n (8*extra n z)
  rw [Nat.mul_left_comm] at g
  unfold copies
  rw [Nat.succ_mul (n/(8*extra n z)),Nat.mul_left_comm (n/(8*extra n z)) 2]
  omega

/-- Lift the power comparison to an additive bit loss.
    In the only nontrivial case K<C, bound the one extra copy of K via C. -/
theorem lift_bits {u v C : Nat} (hp : 0<r) (raw : C≤2^(t*r))
    (h : C^r ≤ (2^u)^r*(K*2^v)^(r+1)) :
    C ≤ K*2^(u+((v+v)+t)) := by
  by_cases b : C≤K
  · exact Nat.le_trans b (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
  have z : K^(r+1)≤K^r*(2^t)^r := by
    rw [Nat.pow_succ,←Nat.pow_mul]
    exact Nat.mul_le_mul_left _ (by omega)
  have z' : (2^v)^(r+1)≤(2^(v+v))^r := by
    rw [Nat.pow_add 2 v v,Nat.mul_pow,←Nat.pow_add]
    exact Nat.pow_le_pow_right (Nat.pow_pos (by decide)) (by omega)
  have full : C^r ≤ (K*2^(u+((v+v)+t)))^r := by
    rw [Nat.mul_pow,Nat.pow_add,Nat.pow_add (m:=v+v),Nat.mul_pow,Nat.mul_pow,
      Nat.mul_comm (K^r),Nat.mul_assoc,Nat.mul_right_comm _ _ (K^r)]
    rw [Nat.mul_pow K] at h
    apply Nat.le_trans h
    rw [Nat.mul_assoc ((2^(v+v))^r),Nat.mul_comm ((2^(v+v))^r)]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul z z')
  exact Nat.le_of_not_lt (fun e => Nat.not_lt_of_le full (Nat.pow_lt_pow_left e (by omega)))


theorem compare (top : Tops n K) (pos : 0<K) (hz : 0<z)
    (hn : 2≤n) (safe : 10*extra n z≤n) :
    cutValue n ≤ K*2^loss n z := by
  obtain ⟨l,g⟩ := fit_blocks hz safe
  have b := budget top pos hz hn (ceil hz n) g (mask_count n) (cube_spec n).2
  have raw : cutValue n≤2^(radius n (copies n z)*copies n z) :=
    Nat.le_trans (Spectrum.raw_cut (by omega)) (Nat.pow_le_pow_right (by decide) (ceil l _))
  apply lift_bits l raw
  apply Nat.le_trans b
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (mulbits (toll _ _) (toll _ _)) _)
    (Nat.pow_le_pow_left (small_bits _ _ _ _) _)

end ILR.Joint.Direct
