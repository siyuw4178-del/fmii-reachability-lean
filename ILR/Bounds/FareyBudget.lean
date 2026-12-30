import ILR.Bounds.FareyNormal
/-! Remove the state reserve.  A single large period pays for the
entire reserve.  Otherwise apply the finite lcm deletion argument.
No weighting averages over real logarithms are used. -/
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

open Direct (bill minimum leverage bill_dvd lift_bits ceil radius)
open Direct.Thin (line pull)

theorem wide_left {f : Nat×Nat→Nat×Nat→Nat}
    (g : Budget n Y) (hw : ∀u∈A,∀v∈B, 0<f u v ∧ f u v≤n*n)
    (sz : mass A+mass B≤n)
    (pay : ∀C, C⊆A → mass C+mass B+1000*Y≤n → Fee f C B (K*(n+1)^(80552*Y)))
    (l : ¬Tiny A (1000*Y)) : Fee f A B (K*(n+1)^(80556*Y)) := by
  obtain ⟨⟨a,b⟩,i,large⟩ : ∃u∈A,1000*Y<u.1+u.2 := by
    apply Classical.byContradiction
    exact fun z => l (fun _ h => Nat.le_of_not_lt (fun e => z ⟨_,h,e⟩))
  obtain ⟨C,s,t,u⟩ := pull i
  have c := pay _ s (by dsimp at large;omega)
  have axis : Fee f [(a,b)] B ((n+1)^(4*Y)) := by
    apply raise _ g.heavy
    apply line _ g.pos (Nat.le_refl 1) (by omega) _ (cube_spec n).2
    intro v h
    rw [show v=(a,b) by simpa using h];exact hw _ i
  have main := axis.join c t
  rw [Nat.mul_comm ((n+1)^(4*Y)),Nat.mul_assoc,←Nat.pow_add,
    show 80552*Y+4*Y=80556*Y by omega] at main
  exact main

theorem leverageAll (top : Cap n K) (g : Budget n Y) (pos : 0<K)
    (safe : 2*((r+1)*(2*(1000*Y)))+1000*Y≤n) (side : Side x y A B) (sz : mass A+mass B≤n) :
    bill absolute A B ^r ≤ (K*(n+1)^(80556*Y))^(r+1) := by
  have full : 0<K*(n+1)^(80556*Y) := Nat.mul_pos pos (Nat.pow_pos (Nat.succ_pos _))
  have leg (c : Fee absolute A B (K*(n+1)^(80556*Y))) :
      bill absolute A B ^r ≤ (K*(n+1)^(80556*Y))^(r+1) :=
    Nat.le_trans (Nat.pow_le_pow_left (minimum c).2 r) (Nat.pow_le_pow_right full (Nat.le_succ _))
  have small (C E) (l : C⊆A) (r : E⊆B) (m : mass C+mass E+1000*Y≤n) :=
    trimFit top g pos (x:=x) (y:=y) ⟨fun _ e => side.1 _ (l e),fun _ e => side.2 _ (r e)⟩ m
  have hm := absolute_bound side sz
  by_cases la : Tiny A (1000*Y)
  · by_cases lb : Tiny B (1000*Y)
    · refine leverage (minimum (Bridge.small_cost side sz)).1 full la lb sz safe ?_
      intro C E l r m
      apply raise (small C E l r m)
      exact Nat.mul_le_mul_left K (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
    apply leg
    exact (wide_left (f:=fun v u => absolute u v) g (fun _ j _ i => hm _ i _ j)
      (by omega) (fun _ l m => (small _ _ (List.Subset.refl _) l (by omega)).flip) lb).flip
  exact leg (wide_left g hm sz (fun _ l => small _ _ l (List.Subset.refl _)) la)

def loss (n Y r : Nat) := let v := bits n*(80556*Y); v+v+radius n r

theorem compare (top : Cap n K) (g : Budget n Y) (pos : 0<K)
    (safe : 2*((r+1)*(2*(1000*Y)))+1000*Y≤n) (rp : 0<r) :
    cutValue n ≤ K*2^loss n Y r := by
  have u := g.lo
  have v := g.hi
  obtain ⟨A,B,x,y,h,floor⟩ := Bridge.optimal (by omega : 2≤n)
  obtain ⟨_,_,sz,_,_,_,side⟩ := h
  have p := (minimum (Bridge.small_cost side sz)).1
  have pay := bill_dvd.mp (Nat.dvd_refl (bill absolute A B))
  have l := floor _ p (fun _ _ _ _ i j => Int.natAbs_dvd_natAbs.mp (pay _ i _ j))
  have high := Nat.le_trans (Nat.pow_le_pow_left l r) (leverageAll top g pos safe side sz)
  have raw : cutValue n≤2^(radius n r*r) :=
    Nat.le_trans (raw_cut g.pos) (Nat.pow_le_pow_right (by decide) (ceil rp _))
  have m := lift_bits (u:=0) (K:=K) (v:=bits n*(80556*Y)) rp raw (by
    rw [Nat.pow_zero, Nat.one_pow, Nat.one_mul]
    exact Nat.le_trans high (Nat.pow_le_pow_left (Nat.mul_le_mul_left K (Direct.toll _ _)) _))
  rw [Nat.zero_add] at m
  exact m

end ILR.Joint.Previsit.Reset
