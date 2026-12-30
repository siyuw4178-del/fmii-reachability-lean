import ILR.Bounds.TailCost
namespace ILR.Joint.Tail.Thin
open Free
open Bridge (lcmList list_spec list_pos Fee Tiny absolute present square cube cubeRoot cube_spec
  heavy_light big_cost reduce_row absolute_bound overhead_power row_payment count_large largeRow)
open Direct (heavyFee toll wages costH bits mulbits)
open Direct.Thin (dirt gateCount free_up borders line exposure)
open Kink.Thin (normal_length unit normal x_pos y_pos axis)
variable {a b c d i j k l n m x y r s t p q z u v h K P Y F D : Nat} {A B C E : Row}


def penalty (k : Nat) := 3*(dirt k*dirt k)
def middleFee (n k j Y K : Nat) :=
  heavyFee n 0 j * (partialFee n j Y K * 2^penalty k)

def fullFee (n k j Y K : Nat) :=
  heavyFee n 0 j*(heavyFee n 0 j*middleFee n k j Y K)

theorem raise {f : Nat × Nat → Nat × Nat → Nat} (g : Fee f A B K) (a : K≤P) : Fee f A B P := by
  obtain ⟨M,p,m,t⟩ := g
  exact ⟨M,p,Nat.le_trans m a,t⟩

theorem hfpos (n j : Nat) : 0<heavyFee n 0 j := Nat.pow_pos (Nat.succ_pos _)

/-- Fund the masks from a *single* long deletion. When no row has one,
    all the labels are already bounded by the same polylogarithmic cutoff. -/
theorem settle (top : Cap n K) (pos : 0<K) (hY : 128≤Y) (ys : Y≤n)
    (scale : n*n≤Y*(Y*Y)) (side : Side x y A B) (sl : Leaning A)
    (sz : mass A+mass B≤n)
    (space : A≠[] → B≠[] → mass A+mass B+(x+y)≤n)
    (cover : n*(n*n)≤period k) (hj : n<cube (j+1)) :
    Fee absolute A B (middleFee n k j Y K) := by
  have hn : 0<n := by omega
  have h := absolute_bound side sz
  by_cases e : ∃ a b, (a,b)∈A ∧ dirt k≤a+b
  · obtain ⟨a,b,t,u⟩ := e
    obtain ⟨C,U,ua,ca,ap,uc,ms,up⟩ := free_up t 0
      (fun _ h => (strict_length (side.1 _ h)).1)
    have g : Side x y C B := ⟨fun _ e => side.1 _ (ca e),side.2⟩
    have r := fit top pos hY ys scale g (fun _ _ w => sl _ _ (ca w))
      (fun ne ne' => by have := up ne;have := space (by intro z;subst A;simp at t) ne';omega)
      cover hj
    have l : Fee absolute U B (heavyFee n 0 j) :=
      line (fun _ e _ g => h _ (ua e) _ g) hn uc (by omega) j hj
    exact l.join (raise r (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))) ap
  by_cases f : ∃ c d, (c,d)∈B ∧ dirt k≤c+d
  · obtain ⟨c,d,t,u⟩ := f
    obtain ⟨C,U,ub,cb,bp,uc,ms,up⟩ := free_up t 0
      (fun _ h => (strict_length (side.2 _ h)).2)
    have g : Side x y A C := ⟨side.1,fun _ e => side.2 _ (cb e)⟩
    have r := fit top pos hY ys scale g sl
      (fun ne ne' => by have := up ne';have := space ne (by intro z;subst B;simp at t);omega)
      cover hj
    have l : Fee (fun v u => absolute u v) U A (heavyFee n 0 j) :=
      line (fun _ e _ g => h _ g _ (ub e)) hn uc (by omega) j hj
    exact (l.join (raise r.flip (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))) bp).flip
  refine ⟨period (dirt k*dirt k),period_pos _,?_,?_⟩
  · exact Nat.le_trans (Binomial.period_le _)
      (Nat.le_trans (Nat.le_mul_of_pos_left _ (enough_one pos n j Y))
        (Nat.le_mul_of_pos_left _ (hfpos n j)))
  rintro ⟨a,b⟩ u ⟨c,d⟩ v
  have p : a+b≤dirt k := Nat.le_of_lt (Nat.lt_of_not_ge (fun g => e ⟨_,_,u,g⟩))
  have q : c+d≤dirt k := Nat.le_of_lt (Nat.lt_of_not_ge (fun g => f ⟨_,_,v,g⟩))
  have z : 0<det a b c d := cut_increasing (strict_length (side.1 _ u)).1
    (strict_length (side.2 _ v)).2 (side.1 _ u) (side.2 _ v)
  have := Direct.bound p q
  exact period_dvd (h _ u _ v).1 (show (det a b c d).natAbs≤ _ by omega)

theorem crop (top : Cap n K) (pos : 0<K) (hY : 128≤Y) (ys : Y≤n)
    (scale : n*n≤Y*(Y*Y)) (side : Side x y A B) (sl : Leaning A)
    (space : mass A+mass B≤n)
    (cover : n*(n*n)≤period k) (hj : n<cube (j+1)) :
    Fee absolute A B (fullFee n k j Y K) := by
  by_cases empty : A=[] ∨ B=[]
  · refine ⟨1,by decide,?_,?_⟩
    · change 0<_
      have l := hfpos n j
      exact Nat.mul_pos l (Nat.mul_pos l (Nat.mul_pos l
        (Nat.mul_pos (enough_one pos n j Y) (Nat.pow_pos (by decide : 0<2)))))
    rcases empty with rfl|rfl <;> simp
  have hn : 0<n := by omega
  obtain ⟨a,b,ha⟩ := present (show A≠[] from fun h => empty (.inl h))
  obtain ⟨c,d,hb⟩ := present (show B≠[] from fun h => empty (.inr h))
  obtain ⟨a',b',c',d',u,v,_,_,rays⟩ := borders side ha hb
  obtain ⟨C,U,ua,ca,ap,uc,ms,up⟩ := free_up u 0
    (fun _ h => (strict_length (side.1 _ h)).1)
  obtain ⟨D,V,vb,db,bp,vc,mt,vp⟩ := free_up v 0
    (fun _ h => (strict_length (side.2 _ h)).2)
  have z' : Side (a'+c') (b'+d') C D :=
    ⟨fun _ h => rays.1 _ (ca h),fun _ h => rays.2 _ (db h)⟩
  have p := settle top pos hY ys scale z' (fun _ _ w => sl _ _ (ca w)) (by omega)
    (fun ne ne' => by have := up ne;have := vp ne';omega) cover hj
  have h := absolute_bound side space
  have l : Fee absolute U B (heavyFee n 0 j) :=
    line (fun _ e _ g => h _ (ua e) _ g) hn uc (by omega) j hj
  have r : Fee (fun v u => absolute u v) V C (heavyFee n 0 j) :=
    line (fun _ e _ g => h _ (ca g) _ (vb e)) hn vc (by omega) j hj
  exact l.join (r.join p.flip bp).flip ap

theorem budget (top : Cap n K) (pos : 0<K) (hY : 128≤Y) (ys : Y≤n)
    (scale : n*n≤Y*(Y*Y)) (cover : n*(n*n)≤period k) (hj : n<cube (j+1)) :
    cutValue n ≤ fullFee n k j Y K := by
  obtain ⟨A,B,x,y,w,floor⟩ := Bridge.optimal (show 2≤n by omega)
  obtain ⟨_,_,sz,_,_,_,side⟩ := w
  have g : Fee absolute A B (fullFee n k j Y K) := by
    rcases Nat.le_total y x with p|p
    · exact crop top pos hY ys scale side (slope side p) sz cover hj
    apply rev_fee
    exact crop top pos hY ys scale (side_swap side) (slope (side_swap side) p)
      (by rw [swap_mass,swap_mass];omega) cover hj
  obtain ⟨P,hp,b,pay⟩ := g
  exact Nat.le_trans (floor P hp (fun _ _ _ _ a b => Int.natAbs_dvd_natAbs.mp (pay _ a _ b))) b


def taxBits (n Y j : Nat) := bits n*(2*(20000*Y))+costH n 0 j+3*Y
def overhead (n Y k j : Nat) :=
  let g := costH n 0 j
  let f := taxBits n Y j
  g+(g+(g+((g+f+f+(g+g))+penalty k)))

theorem fee_bits (n k j Y K : Nat) : fullFee n k j Y K≤K*2^overhead n Y k j := by
  unfold overhead
  apply Direct.Thin.pay (toll _ _)
  apply Direct.Thin.pay (toll _ _)
  apply Direct.Thin.pay (toll _ _)
  have g : heavyFee n 0 j≤2^costH n 0 j := toll _ _
  have f : taxLimit n Y j≤2^taxBits n Y j :=
    mulbits (mulbits (toll _ _) g) (Nat.le_refl _)
  unfold partialFee
  rw [Nat.mul_comm (heavyFee n 0 j) K, Nat.mul_assoc K, Nat.mul_assoc K, Nat.mul_assoc K,
    Nat.mul_assoc K]
  exact Nat.mul_le_mul_left K
    (mulbits (mulbits (mulbits (mulbits g f) f) (mulbits g g)) (Nat.le_refl _))

theorem compare (top : Cap n K) (pos : 0<K) (hY : 128≤Y) (ys : Y≤n)
    (scale : n*n≤Y*(Y*Y)) :
    cutValue n ≤ K*2^overhead n Y (gateCount n) (cubeRoot n) := by
  have u := budget top pos hY ys scale (exposure n) (cube_spec n).2
  exact Nat.le_trans u (fee_bits _ _ _ _ _)

end ILR.Joint.Tail.Thin
