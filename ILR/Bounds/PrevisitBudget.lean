import ILR.Bounds.PrevisitCost

namespace ILR.Joint.Previsit
open Free Spectrum
open Bridge (lcmList list_spec list_pos Fee Tiny absolute present square cube cubeRoot cube_spec
  heavy_light big_cost reduce_row absolute_bound overhead_power)
variable {a b c d i j k l n m x y r s t p q z h Y K : Nat} {A B C D : Row} {L S : List Nat}
  {u v : Nat × Nat}
open Direct (bill minimum leverage smallFee heavyFee bill_dvd lift_bits fit_blocks ceil
  costH costS radius copies mulbits small_bits)

theorem tiny_bill (top : Cap n K) (pos : 0<K) (hz : 0<z) (hn : 0<n)
    (ta : Tiny A z) (tb : Tiny B z) (side : Side x y A B)
    (sz : mass A+mass B≤n) (safe : 2*((r+1)*(2*toll n z))+toll n z≤n)
    (gate : Direct.Thin.gateCount n≤z) (wide : square j≤z) (hj : n<cube (j+1)) :
    0<bill absolute A B ∧ bill absolute A B ^ r ≤ smallFee n z j K ^ (r+1) := by
  have h := (minimum (Bridge.small_cost side sz)).1
  have l : z≤toll n z := by have := allowance n z;omega
  have same {Z : Row} (g : Tiny Z z) : Tiny Z (toll n z) :=
    fun _ a => Nat.le_trans (g _ a) l
  have p : 0<smallFee n z j K := Nat.mul_pos (Nat.mul_pos pos (Nat.pow_pos (Nat.succ_pos _)))
    (Nat.pow_pos (period_pos _))
  refine ⟨h,leverage h p (same ta) (same tb) sz safe ?_⟩
  intro C V ca vb left
  exact fit top pos hz hn (fun _ a => ta _ (ca a)) (fun _ b => tb _ (vb b))
    (x:=x) (y:=y) ⟨fun _ a => side.1 _ (ca a),fun _ b => side.2 _ (vb b)⟩
    left gate wide hj


/-- Same n on the cut and graph sides, with three independent charges:
    heavy rows; small primes and the chosen direction; deletion of headroom. -/
theorem budget (top : Cap n K) (pos : 0<K) (hz : 0<z) (hn : 2≤n)
    (tail : n≤(s+1)*z)
    (safe : 2*((r+1)*(2*toll n z))+toll n z≤n)
    (gate : Direct.Thin.gateCount n≤z) (wide : square j≤z) (hj : n<cube (j+1)) :
    cutValue n ^ r ≤ (heavyFee n s j*heavyFee n s j)^r * smallFee n z j K^(r+1) := by
  obtain ⟨A,B,x,y,h,floor⟩ := Bridge.optimal hn
  obtain ⟨_,_,sz,_,_,_,side⟩ := h
  obtain ⟨C,ca,cov,ta,lc⟩ := heavy_light A z
  obtain ⟨D,db,cov',tb,ld⟩ := heavy_light B z
  have side' : Side x y C D := ⟨fun _ a => side.1 _ (ca a),fun _ b => side.2 _ (db b)⟩
  obtain ⟨p,h⟩ := tiny_bill top pos hz (by omega) ta tb side' (by omega) safe gate wide hj
  have fee := absolute_bound side sz
  have left : Fee absolute (Bridge.largeRow A z) B (heavyFee n s j) :=
    big_cost fee (by omega) (by omega) (by omega) j hj
  have right : Fee (fun v u => absolute u v) (Bridge.largeRow B z) C (heavyFee n s j) :=
    big_cost (fun _ b _ a => fee _ (ca a) _ b) (by omega) (by omega) (by omega) j hj
  have small : Fee absolute C D (bill absolute C D) :=
    ⟨_,p,Nat.le_refl _,bill_dvd.mp (Nat.dvd_refl _)⟩
  obtain ⟨P,hp,b,pay⟩ := left.join (right.join small.flip cov').flip cov
  have g := floor P hp (fun _ _ _ _ a b => Int.natAbs_dvd_natAbs.mp (pay _ a _ b))
  rw [←Nat.mul_assoc] at b
  have high := Nat.pow_le_pow_left (Nat.le_trans g b) r
  rw [Nat.mul_pow] at high
  exact Nat.le_trans high (Nat.mul_le_mul_left _ h)

noncomputable def bitsLoss (n z : Nat) :=
  (costH n (n/z) (cubeRoot n)+costH n (n/z) (cubeRoot n))+
  ((costS n z (cubeRoot n)+costS n z (cubeRoot n))+radius n (copies n (8*z)))

theorem compare (top : Cap n K) (pos : 0<K) (hz : 0<z)
    (hn : 2≤n) (safe : 10*toll n z≤n)
    (gate : Direct.Thin.gateCount n≤z) (wide : square (cubeRoot n)≤z) :
    cutValue n ≤ K*2^bitsLoss n z := by
  obtain ⟨l,g⟩ := fit_blocks (z:=8*z) (by omega) safe
  have b := budget top pos hz hn (ceil hz n) g gate wide (cube_spec n).2
  have raw : cutValue n≤2^(radius n (copies n (8*z))*copies n (8*z)) :=
    Nat.le_trans (Spectrum.raw_cut (by omega)) (Nat.pow_le_pow_right (by decide) (ceil l _))
  apply lift_bits l raw
  apply Nat.le_trans b
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (mulbits (Direct.toll _ _) (Direct.toll _ _)) _)
    (Nat.pow_le_pow_left (small_bits _ _ _ _) _)

end ILR.Joint.Previsit
