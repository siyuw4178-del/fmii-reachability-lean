import ILR.Bounds.FareyTax
/-! Price all lost labels once, including projection and clock interference.
The same payment covers both a bad determinant and its possible occurrence
as the source of an elected projective class. -/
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


theorem goodHit (h : ReadyRows A B x y Y) (s : SafeStock A B S x Y)
    (e : p∈labels A B Y) (cost : ∀u∈A,∀v∈B,¬Shade Y u v → absolute u v∣D)
    (projection : ∀w∈deck [] S x y,∀v∈B, absolute w v∣F)
    (skip : ¬p∣D*F*period (80*Y)) : Useful A B S x y Y p := by
  have l : ¬p∣D := fun i => skip (Nat.dvd_trans (Nat.dvd_trans i (Nat.dvd_mul_right D F))
    (Nat.dvd_mul_right _ _))
  have r : ¬p∣F := fun i => skip (Nat.dvd_trans (Nat.dvd_trans i (Nat.dvd_mul_left F D))
    (Nat.dvd_mul_right _ _))
  obtain ⟨big,pr,t,mem,_,dv⟩ := (valid_hit e).1
  obtain ⟨u,i,f⟩ := List.mem_flatMap.mp mem
  obtain ⟨v,j,rfl⟩ := List.mem_map.mp f
  have side := h.side
  have w := cut_increasing (strict_length (side.1 _ i)).1 (strict_length (side.2 _ j)).2
    (side.1 _ i) (side.2 _ j)
  have g := Int.ofNat_dvd.mpr dv
  rw [Int.toNat_of_nonneg (Int.le_of_lt w)] at g
  refine ⟨pr,big,?_,⟨u,i,v,j,g⟩,?_,?_,?_⟩
  · intro a
    exact skip (Nat.dvd_trans (period_dvd (by omega) (s.size p a)) (Nat.dvd_mul_left _ _))
  · intro a i b j d
    exact Classical.byContradiction (fun z =>
      l (Nat.dvd_trans (Int.natAbs_dvd_natAbs.mpr d) (cost _ i _ j z)))
  · intro b j d
    exact r (Nat.dvd_trans (Int.natAbs_dvd_natAbs.mpr d) (projection _ List.mem_cons_self _ j))
  intro q a b j d
  exact r (Nat.dvd_trans (Int.natAbs_dvd_natAbs.mpr d)
    (projection _ (presentA.mpr (.inr (.inl ⟨q,a,rfl⟩))) _ j))

theorem settleOne (f : Side x y A B) (hY : 0<Y)
    (cost : ∀u∈A,∀v∈B,¬Shade Y u v → absolute u v∣D)
    (dv : volume (labels A B Y)∣F) (pay : D∣F) (i : u∈A) (j : v∈B) :
    absolute u v ∣ F*period Y^3 := by
  by_cases ok : Shade Y u v
  · have g := ok.1
    have w := cut_increasing (strict_length (f.1 _ i)).1 (strict_length (f.2 _ j)).2
      (f.1 _ i) (f.2 _ j)
    have z : absolute u v ≤ Y*Y := by
      have l := Nat.mul_le_mul (Nat.le_add_right u.1 u.2) (Nat.le_add_left v.2 v.1)
      rw [absolute,det,←Int.ofNat_mul,←Int.ofNat_mul]
      rw [det,←Int.ofNat_mul,←Int.ofNat_mul] at w
      omega
    apply Nat.dvd_trans _ (Nat.mul_dvd_mul_right dv _)
    apply small_cover hY z (det_positive f) _ z
    exact List.mem_flatMap.mpr ⟨u,i,List.mem_map.mpr ⟨v,j,by dsimp [absolute];omega⟩⟩
  exact Nat.dvd_trans (Nat.dvd_trans (cost _ i _ j ok) pay) (Nat.dvd_mul_right _ _)

theorem fit (top : Cap n K) (g : Budget n Y) (h : ReadyRows A B x y (2*Y))
    (sz : mass A+mass B+(x+y)+1000*Y≤n) :
    Fee absolute A B (K*(n+1)^(40532*Y)) := by
  classical
  have l := g.lo
  have hi := g.hi
  obtain ⟨S,s⟩ := enoughStock (n:=n) h (by omega) (by omega) (by
    rw [show 2*(2*Y)=4*Y by omega];exact g.primes)
  obtain ⟨D,hD,d,dt⟩ := shadeTax g h.side (by omega)
  obtain ⟨F,hF,f,ft⟩ := projectionTax g h s sz
  let P := (labels A B (2*Y)).filter fun p => decide (Useful A B S x y (2*Y) p)
  have nd : (labels A B (2*Y)).Nodup := filtered _ List.nodup_range
  have real (p) (i : p∈P) : Useful A B S x y (2*Y) p :=
    of_decide_eq_true (List.mem_filter.mp i).2
  have main := output top h s g.sq (by omega) (filtered _ nd) real
  have lp := list_pos P (fun p e => by have := (real p e).big;omega)
  let t := 80*(2*Y)
  let T := D*F*period t
  have got : volume (labels A B (2*Y))∣lcmList P*T := by
    apply all_divide nd (fun _ e => (valid_hit e).1.2.1)
    intro p e
    by_cases a : p∣T
    · exact Nat.dvd_trans a (Nat.dvd_mul_left _ _)
    have j : p∈P := List.mem_filter.mpr ⟨e,decide_eq_true (goodHit h s e dt ft a)⟩
    exact Nat.dvd_trans ((list_spec _ _).mp (Nat.dvd_refl (lcmList P)) _ j) (Nat.dvd_mul_right _ _)
  have m : D∣lcmList P*T := Nat.dvd_trans (Nat.dvd_trans (Nat.dvd_mul_right D F)
    (Nat.dvd_mul_right _ _)) (Nat.dvd_mul_left _ _)
  have e := periodCost g.pos (2*Y)
  refine ⟨lcmList P*T*period (2*Y)^3,
    Nat.mul_pos (Nat.mul_pos lp (Nat.mul_pos (Nat.mul_pos hD hF) (period_pos _)))
      (Nat.pow_pos (period_pos _)),?_,fun _ i _ j =>
      settleOne h.side (by omega) dt got m i j⟩
  apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.le_trans main (Nat.mul_le_mul_left K e))
    (Nat.mul_le_mul (Nat.mul_le_mul d f) (periodCost g.pos t))) (Nat.pow_le_pow_left e 3))
  rw [Nat.mul_assoc K, Nat.mul_assoc K, ←Nat.pow_mul,←Nat.pow_add,←Nat.pow_add,←Nat.pow_add,
      ←Nat.pow_add]
  unfold t
  rw [show 3*(2*Y)+(40000*Y+28*Y+3*(80*(2*Y)))+3*(2*Y)*3=40532*Y by omega]
  exact Nat.le_refl _

end ILR.Joint.Previsit.Reset
