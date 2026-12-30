import ILR.Bounds.TailEffective
namespace ILR.Joint.Tail.Thin
open Free
open Bridge (lcmList list_spec list_pos Fee Tiny absolute present square cube cubeRoot cube_spec
  heavy_light big_cost reduce_row absolute_bound overhead_power row_payment count_large largeRow)
open Direct (heavyFee toll wages costH bits mulbits)
open Direct.Thin (dirt gateCount free_up borders line exposure)
open Kink.Thin (normal_length unit normal x_pos y_pos axis)
variable {a b c d i j k l n m x y r s t p q z u v h K P Y F D : Nat} {A B C E : Row}


def overLine (A : Row) (Y v : Nat) : Row :=
  A.filter (fun p => decide (Y*Y≤128*((p.1+p.2)*v)))

theorem over_total (A : Row) (Y v : Nat) :
    (overLine A Y v).length*(Y*Y)≤128*(mass A*v) := by
  induction A with
  | nil => simp [overLine,mass]
  | cons p l ih =>
    rw [show mass (p::l)=(p.1+p.2)+mass l by simp [mass],Nat.add_mul]
    unfold overLine at ih ⊢
    rw [List.filter_cons]
    split
    · rename_i e
      have := of_decide_eq_true e
      rw [List.length_cons,Nat.succ_mul]
      omega
    omega

def panel (A : Row) (s : Nat) : Row :=
  ((List.range s).flatMap fun a => (List.range s).map fun b => (a,b)).filter
    fun p => A.contains p

theorem in_panel (u : (a,b)∈A) (k : a+b<s) : (a,b)∈panel A s := by
  exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr
    ⟨a,List.mem_range.mpr (by omega),List.mem_map.mpr
      ⟨b,List.mem_range.mpr (by omega),rfl⟩⟩,by simp [u]⟩

theorem panel_length (A : Row) (s : Nat) : (panel A s).length≤s*s := by
  unfold panel
  apply Nat.le_trans (List.length_filter_le _ _)
  rw [Direct.flat_size _ _ (m:=s) (by simp),List.length_range]
  exact Nat.le_refl _

theorem panel_total (A : Row) (Y : Nat) (v0 : v≤n) :
    (panel A (32*(4*v/Y))).length*(Y*Y)≤16384*(n*v) := by
  apply Nat.le_trans (Nat.mul_le_mul_right _ (panel_length _ _))
  rw [Nat.mul_mul_mul_comm,Nat.mul_assoc 32]
  have h := Nat.mul_le_mul_left 32 (Nat.div_mul_le_self (4*v) Y)
  have k := Nat.mul_le_mul h h
  apply Nat.le_trans k
  have r : 32*(4*v)=128*v := by omega
  rw [r,Nat.mul_mul_mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right v v0)

theorem owed (hA : mass A≤n) (v0 : v≤n) (Y : Nat) :
    ∃ C : Row, C⊆A ∧ C.length*(Y*Y)≤16512*(n*v) ∧
      ∀ a b, (a,b)∈A → Bad Y (a+b) v → (a,b)∈C := by
  refine ⟨overLine A Y v++panel A (32*(4*v/Y)),?_,?_,?_⟩
  · intro p hp
    rcases List.mem_append.mp hp with h|h
    · exact (List.mem_filter.mp h).1
    exact List.contains_iff_mem.mp (List.mem_filter.mp h).2
  · rw [List.length_append,Nat.add_mul]
    have g := panel_total A Y v0
    have e := over_total A Y v
    have := Nat.mul_le_mul_right v hA
    omega
  intro a b u bad
  apply List.mem_append.mpr
  rcases bad with bad|bad
  · exact .inl (List.mem_filter.mpr ⟨u,decide_eq_true bad⟩)
  exact .inr (in_panel u bad)

theorem pay_tail (hY : 128≤Y) (ys : Y≤n) (v0 : 0<v) (vm : v≤n)
    (e : z*Y≤4*v) :
    ∃ R, 0<R ∧ R≤(n*n)^(4*z) ∧
        4*z*(Y*Y)≤16*(n*v) ∧ ∀ j, v-4*z≤j → j<v → j∣R := by
  let C : Row := (List.range (4*z)).map (fun i => (i,0))
  have u := step_width hY v0 e
  obtain ⟨R,p,g,t⟩ := row_payment (n:=n) C (fun p => v-1-p.1) (by
    intro p hp
    obtain ⟨i,m,rfl⟩ := List.mem_map.mp hp
    have := List.mem_range.mp m
    have := Nat.le_mul_of_pos_right n (show 0<n by omega)
    dsimp;omega)
  refine ⟨R,p,by simpa [C] using g,?_,?_⟩
  · have f := Nat.mul_le_mul e ys
    rw [Nat.mul_assoc z,Nat.mul_assoc 4,Nat.mul_comm v n] at f
    rw [Nat.mul_assoc 4]
    omega
  intro j lo hi
  have f := t (v-1-j,0) (List.mem_map.mpr
    ⟨_,List.mem_range.mpr (by omega : v-1-j<4*z),rfl⟩)
  dsimp at f
  rwa [show v-1-(v-1-j)=j by omega] at f


def Charges (A : Row) (Y P c d : Nat) : Prop :=
  (∀ j, d+c-4*tip Y d c≤j → j<d+c → j∣P) ∧
  (∀ a b, (a,b)∈A → Bad Y (a+b) (d+c) → (det a b c d).natAbs∣P)

theorem Charges.mono (ok : Charges A Y P c d) (div : P∣F) : Charges A Y F c d :=
  ⟨fun _ l h => Nat.dvd_trans (ok.1 _ l h) div,fun _ _ u b => Nat.dvd_trans (ok.2 _ _ u b) div⟩

theorem ledger (side : Side x y A B) (sz : mass A+mass B≤n) (hY : 128≤Y) (ys : Y≤n)
    (sub : E⊆B) :
    ∃ P k, 0<P ∧ P≤(n*n)^k ∧ k*(Y*Y)≤20000*(n*mass E) ∧
      ∀ c d, (c,d)∈E → Charges A Y P c d := by
  induction E with
  | nil => exact ⟨1,0,by decide,by simp,by simp,by simp⟩
  | cons p E ih =>
    obtain ⟨c,d⟩ := p
    have v := sub (List.mem_cons_self (a:=(c,d)))
    have v0 : 0<d+c := by
      have r : 0<det x y c d := side.2 _ v
      have := y_pos r;omega
    have vm : d+c≤n := by
      have p : c+d≤mass B := mass_ge v
      omega
    obtain ⟨C,hc,ct,all⟩ := owed (by omega : mass A≤n) vm Y
    obtain ⟨T,t0,tb,tc,tg⟩ := pay_tail hY ys v0 vm (tip_cost _ _ _)
    obtain ⟨R,r0,rb,rg⟩ := row_payment (n:=n) C (fun u => absolute u (c,d))
      (fun _ g => absolute_bound side sz _ (hc g) _ v)
    obtain ⟨M,m,m0,mb,mc,mg⟩ := ih (fun _ g => sub (List.mem_cons_of_mem _ g))
    refine ⟨M*(T*R),m+(4*tip Y d c+C.length),Nat.mul_pos m0 (Nat.mul_pos t0 r0),
      by rw [Nat.pow_add,Nat.pow_add];exact Nat.mul_le_mul mb (Nat.mul_le_mul tb rb),?_,?_⟩
    · rw [show mass ((c,d)::E)=d+c+mass E by simp [mass];omega,
        Nat.mul_add n,Nat.add_mul m,Nat.add_mul (4*tip Y d c)]
      omega
    intro i j f
    rcases List.mem_cons.mp f with e|e
    · cases e
      apply Charges.mono _ (Nat.dvd_mul_left (T*R) M)
      exact ⟨fun _ l h => Nat.dvd_trans (tg _ l h) (Nat.dvd_mul_right _ _),
        fun _ _ u h => Nat.dvd_trans (rg _ (all _ _ u h)) (Nat.dvd_mul_left _ _)⟩
    exact (mg _ _ e).mono (Nat.dvd_mul_right _ _)

def taxLimit (n Y j : Nat) :=
  (n+1)^(2*(20000*Y)) * heavyFee n 0 j * 2^(3*Y)

theorem fixed_bill (side : Side x y A B) (sz : mass A+mass B≤n) (hY : 128≤Y) (ys : Y≤n)
    (scale : n*n≤Y*(Y*Y)) (hj : n<cube (j+1)) :
    ∃ P, 0<P ∧ P≤taxLimit n Y j ∧ ∀ c d, (c,d)∈B →
      Covers Y P d c ∧ Charges A Y P c d := by
  obtain ⟨L,k,l0,lb,lc,lg⟩ := ledger side sz hY ys (List.Subset.refl B)
  have hn : 0<n := by omega
  obtain ⟨S,s0,sb,sg⟩ := axis (A:=B) (fun p => p.1+p.2) (by omega : mass B≤n)
    (fun _ v => ⟨(strict_length (side.2 _ v)).2,Nat.le_refl _⟩) hn hj
  have kl : k≤20000*Y := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (by omega : 0<Y) (by omega : 0<Y))
    rw [Nat.mul_assoc 20000]
    exact Nat.le_trans lc (Nat.mul_le_mul_left _
      (Nat.le_trans (Nat.mul_le_mul_left _ (by omega : mass B≤n)) scale))
  have ll : L ≤ (n+1)^(2*(20000*Y)) := by
    rw [Nat.pow_mul (n+1),Nat.pow_two]
    exact Nat.le_trans lb (Nat.le_trans
      (Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)) _)
      (Nat.pow_le_pow_right (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) kl))
  refine ⟨L*S*period Y,Nat.mul_pos (Nat.mul_pos l0 s0) (period_pos _),
    Nat.mul_le_mul (Nat.mul_le_mul ll sb) (Binomial.period_le _),?_⟩
  intro c d v
  have ch := (lg c d v).mono (Nat.dvd_trans (Nat.dvd_mul_right L S)
    (Nat.dvd_mul_right _ (period Y)))
  refine ⟨?_,ch⟩
  intro i ip lim
  rcases lim with h|⟨l,h⟩
  · exact Nat.dvd_trans (period_dvd ip h) (Nat.dvd_mul_left _ _)
  by_cases p : i<d+c
  · exact ch.1 i l p
  rw [show i=c+d by omega]
  exact Nat.dvd_trans (sg _ v) (Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_mul_right _ _))

end ILR.Joint.Tail.Thin
