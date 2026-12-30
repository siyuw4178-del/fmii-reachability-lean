import ILR.Bounds.FareyStock
/-! Charge every determinant that is too large for the window, or has
a left partner shorter than the local Farey parameter. -/
namespace ILR.Joint.Previsit.Reset
open Free Spectrum
open Bridge (Slot red blue shade_len mstep lcmList list_spec list_pos slots slots_len
  front front_zero front_bound aligned_prefix residual color_step front_step)
open Direct (addR addL scaleR scaleL)
variable {a b c d i j k l n m x y r s t p q z h Y : Nat} {A B : Row} {L : List Nat}

variable {S P : List Nat} {u v : Nat × Nat} {K : Nat}

open Bridge (Fee Tiny absolute present square cube cubeRoot cube_spec
  heavy_light big_cost reduce_row absolute_bound overhead_power row_payment count_large largeRow)
open Direct (heavyFee toll wages costH bits mulbits)
variable {C E : Row} {F D : Nat}

open Tail.Thin (raise)
open Kink.Thin (x_pos y_pos axis)

variable {j₀ : Nat}


structure Budget (n Y : Nat) : Prop where
  lo : 128≤Y
  hi : 160*Y≤n
  scale : n*n≤Y*(Y*Y)
  natural : square (cubeRoot n)≤Y
  primes : bits n*(2*(n/(2*Y))+6)≤4*Y

theorem Budget.pos (g : Budget n Y) : 0<n := by have := g.lo;have := g.hi;omega

theorem Budget.sq (g : Budget n Y) : n≤2*Y*(2*Y) := by
  have lo := g.lo
  have sz := g.hi
  have u : n≤Y*Y := Nat.le_of_mul_le_mul_left
    (Nat.le_trans g.scale (Nat.mul_le_mul_right _ (show Y≤n by omega))) g.pos
  exact Nat.le_trans u (Nat.mul_le_mul (by omega) (by omega))

theorem Budget.heavy (g : Budget n Y) : heavyFee n 0 (cubeRoot n) ≤ (n+1)^(4*Y) := by
  exact Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.mul_le_mul_left 4 g.natural)

theorem smallToShade (hY : 0<Y) (ok : ¬Tail.Thin.Bad Y (a+b) (d+c)) :
    Shade (2*Y) (a,b) (c,d) := by
  have le : 128*((a+b)*(d+c))<Y*Y := Nat.lt_of_not_ge (fun h => ok (.inl h))
  have low : 32*(4*(d+c)/Y)≤a+b := Nat.le_of_not_lt (fun h => ok (.inr h))
  have div : 8*(c+d)/(2*Y)≤4*(d+c)/Y := by
    rw [Nat.le_div_iff_mul_le hY]
    have h := Nat.div_mul_le_self (8*(c+d)) (2*Y)
    rw [Nat.mul_left_comm _ 2] at h
    omega
  unfold Shade
  dsimp
  rw [Nat.mul_mul_mul_comm 2 Y 2 Y,Nat.add_comm c d]
  rw [Nat.add_comm c d] at div
  constructor <;> omega

theorem feeLine {f : Nat×Nat→Nat×Nat→Nat} (q : Fee f A B ((n*n)^l))
    (lim : 2*l≤j) : Fee f A B ((n+1)^j) := by
  apply raise q
  rw [Nat.mul_pow,←Nat.pow_add]
  exact Nat.le_trans (Nat.pow_le_pow_left (Nat.le_succ _) _)
    (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))

theorem shadeTax (g : Budget n Y) (f : Side x y A B) (sz : mass A+mass B≤n) :
    ∃D, 0<D ∧ D≤(n+1)^(40000*Y) ∧
      ∀u∈A,∀v∈B,¬Shade (2*Y) u v → absolute u v∣D := by
  have lo := g.lo
  have hi := g.hi
  obtain ⟨D,k,h,z,m,p⟩ := Tail.Thin.ledger f sz lo (by omega) (List.Subset.refl B)
  have l : k≤20000*Y := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (by omega : 0<Y) (by omega : 0<Y))
    rw [Nat.mul_assoc 20000]
    exact Nat.le_trans m (Nat.mul_le_mul_left _
      (Nat.le_trans (Nat.mul_le_mul_left _ (by omega : mass B≤n)) g.scale))
  refine ⟨D,h,?_,?_⟩
  · rw [Nat.mul_pow,←Nat.pow_add] at z
    exact Nat.le_trans z (Nat.le_trans (Nat.pow_le_pow_left (Nat.le_succ _) _)
      (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)))
  rintro ⟨a,b⟩ i ⟨c,d⟩ j e
  exact (p c d j).2 _ _ i (Classical.byContradiction
    (fun h' => e (smallToShade (by omega : 0<Y) h')))

theorem projectionTax (g : Budget n Y) (f : ReadyRows A B x y (2*Y))
    (s : SafeStock A B S x (2*Y)) (sz : mass A+mass B+(x+y)+1000*Y≤n) :
    Fee absolute (deck [] S x y) B ((n+1)^(28*Y)) := by
  have len : (deck [] S x y).length=7 := by simp [deck,Fast.boost,s.six]
  have bl := count f.cb.1 (show mass B≤n by omega) (cube_spec _).2
  have h := g.natural
  have l := g.lo
  apply feeLine (l:=B.length*(deck [] S x y).length) _ (by rw [len];omega)
  apply Bridge.charge_line
  rintro ⟨a,b⟩ i ⟨c,d⟩ j
  have t := f.side.2 _ j
  have m : c+d≤n := Nat.le_trans (mass_ge j) (by omega)
  have v : 0<det a b c d ∧ a+b≤n := by
    rcases presentA.mp i with u|⟨q,e,k⟩|e
    · cases u;exact ⟨t,by omega⟩
    · cases k
      have r := (readyQuick f s e).2
      have := s.size _ e
      exact ⟨cut_increasing (strict_length r).1 (strict_length t).2 r t,by omega⟩
    contradiction
  have hi := Direct.bound v.2 m
  change 0<(det a b c d).natAbs ∧ (det a b c d).natAbs≤n*n
  omega

theorem periodCost (hn : 0<n) (k : Nat) : period k≤(n+1)^(3*k) :=
  Nat.le_trans (Binomial.period_le _) (Nat.pow_le_pow_left (by omega) _)

end ILR.Joint.Previsit.Reset
