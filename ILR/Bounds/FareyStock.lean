import ILR.Bounds.FareyOutput
/-! A new stock of six distinct clock primes, avoiding every red coordinate
without assuming bounded periods. -/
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


theorem room_prime (g : 5≤Y) (h : 0<F) (l : F≤2^(2*Y)) :
    ∃p, Prime p ∧ 4*Y<p ∧ p≤80*Y ∧ ¬p∣F := by
  apply Classical.byContradiction
  intro miss
  have sq : 80*Y≤4*Y*(4*Y) := by
    have := Nat.mul_le_mul_right (4*Y) (show 20≤4*Y by omega)
    omega
  have lim : period (80*Y) ∣ period (4*Y)^3*F := by
    apply Binomial.covers
    intro t u v
    apply coverage (k:=80*Y) _ u v
    intro p i pr pi sz
    by_cases e : p≤4*Y
    · apply Nat.dvd_trans _ (Nat.dvd_mul_right _ F)
      apply cubed (by omega) (Nat.pow_pos (by have := pr.1;omega)) (Nat.le_trans sz sq)
      intro q g d
      rwa [prime_pow g pr d]
    have eq : i=1 := by
      by_cases b : 2≤i
      · have y := Nat.le_trans (Nat.pow_le_pow_right (show 0<p by omega) b) sz
        rw [Nat.pow_two] at y
        have := Nat.mul_lt_mul_of_lt_of_lt (show 4*Y<p by omega) (show 4*Y<p by omega)
        omega
      omega
    rw [eq,Nat.pow_one] at sz ⊢
    exact Nat.dvd_trans (Classical.byContradiction
      (fun d => miss ⟨p,pr,by omega,sz,d⟩)) (Nat.dvd_mul_left _ _)
  have low : 2^(39*Y)≤period (80*Y) := Bridge.period_ge (by omega)
  have high := Nat.pow_le_pow_left (Binomial.period_le (4*Y)) 3
  rw [←Nat.pow_mul] at high
  have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    (Nat.le_trans low (Nat.le_trans (Nat.le_of_dvd (Nat.mul_pos (Nat.pow_pos (period_pos _)) h) lim)
      (mulbits high l)))
  omega

theorem room_stock (h : 0<F) (g : 5≤Y) (lim : 80*Y≤n) (t : Nat)
    (price : F*(n+1)^t≤2^(2*Y)) :
    ∃S : List Nat, Fast.Stock S Y ∧ S.length=t ∧ ∀q∈S, q≤80*Y ∧ ¬q∣F := by
  induction t generalizing F with
  | zero => exact ⟨[],⟨.nil,by simp⟩,rfl,by simp⟩
  | succ t ih =>
    obtain ⟨p,pr,lo,hi,ne⟩ := room_prime g h
      (Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _))) price)
    rw [Nat.pow_succ,Nat.mul_comm ((n+1)^t),←Nat.mul_assoc] at price
    have p0 : 0<p := by omega
    obtain ⟨S,⟨nd,u⟩,len,z⟩ := ih (Nat.mul_pos h p0)
      (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left F (by omega))) price)
    have non : p∉S := fun i => (z _ i).2 (Nat.dvd_mul_left _ _)
    refine ⟨p::S,⟨List.nodup_cons.mpr ⟨non,nd⟩,?_⟩,by simp[len],?_⟩
    · intro q a
      rcases List.mem_cons.mp a with rfl|e
      · exact ⟨pr,lo⟩
      exact u _ e
    intro q a
    rcases List.mem_cons.mp a with rfl|e
    · exact ⟨hi,ne⟩
    exact ⟨(z _ e).1,fun d => (z _ e).2 (Nat.dvd_trans d (Nat.dvd_mul_right _ _))⟩

theorem primeRows (A : Row) (g : 5≤Y) (lim : 80*Y≤n) (r : ∀u∈A, 0<u.1)
    (sz : mass A≤n) (e : bits n*(2*(n/Y)+6)≤2*Y) :
    ∃S : List Nat, Fast.Stock S Y ∧ S.length=6 ∧ (∀q∈S,q≤80*Y) ∧
      ∀q∈S,∀u∈A,¬q∣u.1 := by
  have l : (largeRow A Y).length ≤ n/Y := by
    rw [Nat.le_div_iff_mul_le (by omega : 0<Y)]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_succ Y)) (Nat.le_trans (count_large _ _) sz)
  obtain ⟨F,f,h,du⟩ := row_payment (n:=n) (largeRow A Y) Prod.fst (fun u he => by
    have i := (List.mem_filter.mp he).1
    have j := mass_ge (a:=u.1) (b:=u.2) i
    have := Nat.le_mul_of_pos_right n (show 0<n by omega)
    exact ⟨r _ i,by omega⟩)
  have y : F*(n+1)^6≤2^(2*Y) := by
    apply Nat.le_trans (Nat.mul_le_mul_right _ h)
    refine Nat.le_trans (show _ ≤ (n+1)^(2*(n/Y)+6) from ?_) ?_
    · rw [Nat.pow_add,Nat.pow_mul,Nat.pow_two]
      exact Nat.mul_le_mul_right _ (Nat.le_trans
        (Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)) _)
        (Nat.pow_le_pow_right (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) l))
    exact Nat.le_trans (Direct.toll _ _) (Nat.pow_le_pow_right (by decide) e)
  obtain ⟨S,st,six,hi⟩ := room_stock f g lim _ y
  refine ⟨S,st,six,fun _ e => (hi _ e).1,?_⟩
  intro q i u j d
  have := Nat.le_of_dvd (r _ j) d
  have := (st.2 _ i).2
  exact (hi _ i).2 (Nat.dvd_trans d (du _ (List.mem_filter.mpr ⟨j,decide_eq_true (by omega)⟩)))

theorem enoughStock (g : ReadyRows A B x y Y) (lim : 80*Y≤n)
    (sz : mass A+mass B+(x+y)≤n) (e : bits n*(2*(n/Y)+6)≤2*Y) :
    ∃S, SafeStock A B S x Y := by
  have r (u) (m : u∈(x,y)::(A++B)) : 0<u.1 := by
    rcases List.mem_cons.mp m with rfl|a
    · exact g.red
    rcases List.mem_append.mp a with h|h
    · exact Nat.lt_trans (g.left _ h).1 (g.left _ h).2
    exact (g.right _ h).1
  obtain ⟨S,stock,six,size,d⟩ := primeRows _ g.size lim r (by
    rw [show mass ((x,y)::(A++B))=x+y+mass (A++B) by simp [mass],Direct.Thin.mass_join];omega) e
  refine ⟨S,stock,six,size,?_,?_,?_⟩
  · exact fun q i => d q i _ List.mem_cons_self
  · exact fun q i u j => d q i _ (List.mem_cons_of_mem _ (List.mem_append.mpr (.inl j)))
  exact fun q i u j => d q i _ (List.mem_cons_of_mem _ (List.mem_append.mpr (.inr j)))

end ILR.Joint.Previsit.Reset
