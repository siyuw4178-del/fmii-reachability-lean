import ILR.Bounds.PrevisitGraph

namespace ILR.Joint.Previsit
open Free Spectrum
open Bridge (lcmList list_spec list_pos Fee Tiny absolute present square cube cubeRoot cube_spec
  heavy_light big_cost reduce_row absolute_bound overhead_power)
variable {a b c d i j k l n m x y r s t p q z h Y K : Nat} {A B C D : Row} {L S : List Nat}
  {u v : Nat × Nat}

theorem strip_pow (hp : Prime p) (e : ¬p∣b) (h : p^i∣b*a) : p^i∣a := by
  induction i generalizing a with
  | zero => simp
  | succ i ih =>
    rw [Nat.pow_succ,Nat.mul_comm] at h
    have h0 := strip hp e (Nat.dvd_trans (Nat.dvd_mul_right _ _) h)
    obtain ⟨v,rfl⟩ := h0
    rw [Nat.mul_left_comm b] at h
    rw [Nat.pow_succ,Nat.mul_comm]
    exact Nat.mul_dvd_mul_left _ (ih (Nat.dvd_of_mul_dvd_mul_left (by have := hp.1;omega) h))

theorem prime_pow (hp : Prime p) (hq : Prime q) (d : p∣q^i) : p=q := by
  by_cases e : p∣q
  · exact (hq.2 p e).resolve_left (by have := hp.1;omega)
  induction i with
  | zero => have : p=1 := Nat.eq_one_of_dvd_one d;have := hp.1;omega
  | succ i ih =>
    rw [Nat.pow_succ,Nat.mul_comm] at d
    exact ih (strip hp e d)

theorem expose (hp : Prime p) (a : Nat) (ha : 0<a) (dv : p∣a) :
    ∃ i b, 0<i ∧ a=p^i*b ∧ ¬p∣b := by
  have h := hp.1
  have u : a<p^a := Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by omega) a)
  obtain ⟨j,e,w⟩ := least_exists (F:=fun i => ¬p^i∣a) a
    (fun d => Nat.not_le_of_lt u (Nat.le_of_dvd ha d))
  have j0 : 1<j := by
    by_cases f : j=0
    · simp [f] at e
    by_cases f : j=1
    · simp [f,dv] at e
    omega
  have dd : p^(j-1)∣a := Classical.byContradiction (fun h => by have := w _ h;omega)
  obtain ⟨b,v⟩ := dd
  refine ⟨j-1,b,by omega,v,?_⟩
  intro q
  apply e
  rw [show j=(j-1)+1 by omega,Nat.pow_succ,v]
  exact Nat.mul_dvd_mul_left _ q

theorem coverage (g : ∀ p i, Prime p → 0<i → p^i≤k → p^i∣m) (ha : 0<a) (sz : a≤k) :
    a∣m := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases e : a=1
    · simp [e]
    obtain ⟨p,h,d⟩ := factor (show 1<a by omega)
    obtain ⟨i,b,pi,v,ne⟩ := expose h a ha d
    have b0 : 0<b := by by_cases z : b=0; simp [z] at v;omega;omega
    have p0 : 1<p^i := by
      have := (Nat.pow_lt_pow_iff_right h.1).mpr pi
      simpa using this
    have y := Nat.mul_lt_mul_of_pos_right p0 b0
    rw [Nat.one_mul] at y
    obtain ⟨l,e⟩ := ih b (by omega) b0 (by omega)
    have f := g p i h pi (by have := Nat.le_mul_of_pos_right (p^i) b0;omega)
    rw [e] at f
    rw [v,Nat.mul_comm,e]
    exact Nat.mul_dvd_mul_left _ (strip_pow h ne f)

def Mark (k a : Nat) := 3≤a ∧ a≤k ∧ ∃ p i, Prime p ∧ a=p^i ∧ k<a*p

theorem mark_above (h : Prime p) (t : 0<i) (size : p^i≤k) (big : 4≤k) :
    ∃ a, Mark k a ∧ p^i∣a := by
  have hp := h.1
  have u : k<p^k := Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by omega) k)
  obtain ⟨j,e,w⟩ := least_exists (F:=fun i => k<p^i) k u
  have j0 : i<j := (Nat.pow_lt_pow_iff_right hp).mp (by omega)
  have v : p^(j-1)≤k := Nat.le_of_not_lt (by intro f;have := w _ f;omega)
  have hi : k<p^(j-1)*p := by rw [←Nat.pow_succ,show (j-1).succ=j by omega];exact e
  have lower : p≤p^(j-1) := by
    have z := (Nat.pow_le_pow_iff_right hp).mpr (show 1≤j-1 by omega)
    simpa using z
  have p3 : 3≤p^(j-1) := by
    apply Nat.le_of_not_lt
    intro h
    have := Nat.mul_le_mul (show p^(j-1)≤2 by omega) (show p≤2 by omega)
    omega
  exact ⟨_,⟨p3,v,p,j-1,h,rfl,hi⟩,Nat.pow_dvd_pow _ (by omega)⟩

theorem mark_only (h : Mark k a) (f : Prime p) (z : p∣a) : ∃ i, a=p^i ∧ k<a*p := by
  obtain ⟨_,_,q,i,g,rfl,d⟩ := h
  exact ⟨i,by rw [prime_pow f g z],by rw [prime_pow f g z];exact d⟩

theorem mark_unique (ha : Mark k a) (hb : Mark k b) (f : Prime p) (z : p∣a) (w : p∣b) : a=b := by
  obtain ⟨i,x,hi⟩ := mark_only ha f z
  obtain ⟨j,y,hj⟩ := mark_only hb f w
  rw [x] at hi;rw [y] at hj
  rw [←Nat.pow_succ,Nat.succ_eq_add_one] at hi hj
  have := (Nat.pow_lt_pow_iff_right f.1).mp (show p^i<p^(j+1) by rw [←x];have := ha.2.1;omega)
  have := (Nat.pow_lt_pow_iff_right f.1).mp (show p^j<p^(i+1) by rw [←y];have := hb.2.1;omega)
  rw [x,y,show i=j by omega]

end ILR.Joint.Previsit
