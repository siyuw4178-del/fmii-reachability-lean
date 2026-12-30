import ILR.Bounds.Universal

/-! Refined modular arithmetic: a single period only needs gcd(a,b)
    and a pair only needs the exponent of the quotient lattice. -/
namespace ILR.Joint
variable {n m t B P a b c d x y i j r s : Nat} {α β H : Int}

theorem Signature.transport (sig : Signature n (n*B) P x y i j)
    (D : Int) (ha : H ∣ α*P) (hb : H ∣ β*P) (old : H ∣ form α β x y - D) :
    H ∣ form α β i j - D := by
  have change : ∀ p q, p%P=q%P → ∀ t : Int, H ∣ t*P → H ∣ t*q-t*p := by
    intro p q e t h
    have up : p = p%P + P*(p/P) := by rw [Nat.add_comm,Nat.div_add_mod]
    have uq : q = q%P + P*(q/P) := by rw [Nat.add_comm,Nat.div_add_mod]
    have eq : t*q-t*p = (t*P)*(↑(q/P:Nat)-↑(p/P:Nat)) := by
      conv => lhs; lhs; rhs; rw [uq]
      conv => lhs; rhs; rhs; rw [up]
      simp only [e,Int.ofNat_add,Int.ofNat_mul,Int.mul_add,Int.mul_sub,Int.mul_assoc]
      omega
    rw [eq]
    exact Int.dvd_trans h (Int.dvd_mul_right _ _)
  have e := Int.dvd_add old (Int.dvd_add (change _ _ sig.red α ha) (change _ _ sig.blue β hb))
  unfold form at *
  rw [show α*i+β*j-D = α*x+β*y-D + (α*i-α*x+(β*j-β*y)) by omega]
  exact e

theorem Signature.move_nn (sig : Signature n (n*B) P x y i j)
    (hr : r+s ≤ B) (ha : -(n:Int) ≤ α ∧ α ≤ n) (hb : -(n:Int) ≤ β ∧ β ≤ n)
    (da : H ∣ α*P) (db : H ∣ β*P)
    (old : NNmultiple H (form α β x y - form α β r s)) :
    NNmultiple H (form α β i j - form α β r s) := by
  have := (sig.signs _ _ _ ha hb (offset hr ha hb)).2
  exact ⟨by have := old.1; omega, sig.transport _ da db old.2⟩

structure PairMod (P a b c d : Nat) : Prop where
  u : det a b c d ∣ (a:Int)*P
  v : det a b c d ∣ (b:Int)*P
  w : det a b c d ∣ (c:Int)*P
  z : det a b c d ∣ (d:Int)*P

theorem PairMod.of_dvd (h : det a b c d ∣ (P:Int)) : PairMod P a b c d :=
  ⟨Int.dvd_trans h (Int.dvd_mul_left _ _),Int.dvd_trans h (Int.dvd_mul_left _ _),
   Int.dvd_trans h (Int.dvd_mul_left _ _),Int.dvd_trans h (Int.dvd_mul_left _ _)⟩

theorem Signature.pair (sig : Signature n (n*B) P x y i j)
    (hr : r+s ≤ B) (hu : a+b ≤ n) (hv : c+d ≤ n)
    (hp : 0 < det a b c d) (he : PairMod P a b c d) (h : Hit2 r s a b c d x y) :
    Hit2 r s a b c d i j := by
  obtain ⟨m,l⟩ := (cramer_iff hp).mp h
  refine (cramer_iff hp).mpr ⟨sig.move_nn hr (by omega) (by omega) he.z ?_ m,
    sig.move_nn hr (by omega) (by omega) ?_ he.u l⟩
  · rw [Int.neg_mul]; exact Int.dvd_neg.mpr he.w
  · rw [Int.neg_mul]; exact Int.dvd_neg.mpr he.v

/-- If both coordinates preserve a common multiple of gcd(a,b),
    the missing coordinate factor can be recovered from collinearity. -/
theorem recover (ha : 0<a) (hc : a*y=b*x) (hx : Nat.gcd a b ∣ x)
    (hy : Nat.gcd a b ∣ y) : a ∣ x := by
  have g := Nat.gcd_pos_of_pos_left b ha
  apply Nat.dvd_of_mul_dvd_mul_left g
  rw [← Nat.gcd_mul_right a x b]
  apply Nat.dvd_gcd
  · rw [Nat.mul_comm (Nat.gcd a b)]
    exact Nat.mul_dvd_mul_left a hx
  · rw [Nat.mul_comm (Nat.gcd a b),← hc]
    exact Nat.mul_dvd_mul_left a hy

theorem Signature.single (sig : Signature n (n*B) P x y i j)
    (hr : r+s ≤ B) (hu : a+b ≤ n) (hp : 0 < a+b)
    (h : Nat.gcd a b ∣ P) (hit : Hit1 r s a b x y) : Hit1 r s a b i j := by
  obtain ⟨k,rfl,rfl⟩ := hit
  have hz := sig.zero (α:=-(b:Int)) (β:=a) hr (by omega) (by omega)
  have hc : second a b r s i j = 0 :=
    hz.mp (by simpa [second] using (cramer_mul a b 0 1 r s k 0).2)
  have lift : ∀ α β : Int, (-(n:Int)≤α ∧ α≤n) → (-(n:Int)≤β ∧ β≤n) →
      NNmultiple (Nat.gcd a b) (form α β (r+a*k) (s+b*k)-form α β r s) →
      NNmultiple (Nat.gcd a b) (form α β i j-form α β r s) :=
    fun α β p q => (sig.nn hr p q (Int.ofNat_dvd.mpr h)).mp
  have ux := lift 1 0 (by omega) (by omega)
  have uy := lift 0 1 (by omega) (by omega)
  simp [form] at ux uy
  have e := Int.ofNat_dvd.mpr (Nat.dvd_trans (Nat.gcd_dvd_left a b) (Nat.dvd_mul_right a k))
  have f := Int.ofNat_dvd.mpr (Nat.dvd_trans (Nat.gcd_dvd_right a b) (Nat.dvd_mul_right b k))
  simp only [Int.ofNat_mul] at e f
  rw [show (r:Int)+↑a*↑k-r = ↑a*↑k by omega] at ux
  rw [show (s:Int)+↑b*↑k-s = ↑b*↑k by omega] at uy
  have px := ux ⟨Int.mul_nonneg (Int.ofNat_nonneg _) (Int.ofNat_nonneg _),e⟩
  have py := uy ⟨Int.mul_nonneg (Int.ofNat_nonneg _) (Int.ofNat_nonneg _),f⟩
  obtain ⟨xi,uy'⟩ := px
  obtain ⟨yj,vy'⟩ := py
  have xx : i = r+(i-r) := by omega
  have yy : j = s+(j-s) := by omega
  rw [← Int.ofNat_sub (show r≤i by omega)] at uy'
  rw [← Int.ofNat_sub (show s≤j by omega)] at vy'
  have dx := Int.ofNat_dvd.mp uy'
  have dy := Int.ofNat_dvd.mp vy'
  have line : a*(j-s)=b*(i-r) := by
    simp only [second,form,Int.neg_mul] at hc

    simp only [← Int.ofNat_mul] at hc
    rw [Nat.mul_sub,Nat.mul_sub]
    omega
  by_cases hpos : 0<a
  · obtain ⟨t,hk⟩ := recover hpos line dx dy
    rw [hk,Nat.mul_left_comm b] at line
    have := Nat.eq_of_mul_eq_mul_left hpos line
    exact ⟨t,by omega,by omega⟩
  have bp : 0<b := by omega
  rw [Nat.gcd_comm] at dx dy
  obtain ⟨t,hk⟩ := recover bp line.symm dy dx
  rw [hk,Nat.mul_left_comm a] at line
  have := Nat.eq_of_mul_eq_mul_left bp line.symm
  exact ⟨t,by omega,by omega⟩

end ILR.Joint
