import ILR.Bounds.Cramer

namespace ILR.Joint
variable {a b c d r s x y i j k l n D P B : Nat} {α β H : Int}

theorem Signature.symm (sig : Signature n D P x y i j) : Signature n D P i j x y :=
  ⟨sig.red.symm, sig.blue.symm, fun α β d ha hb hd =>
    ⟨(sig.signs α β d ha hb hd).1.symm,(sig.signs α β d ha hb hd).2.symm⟩⟩

/-- Bound the affine offset by nB (not 2nB), using the sum of
    the two coordinates as length. -/
theorem offset (hr : r+s ≤ B)
    (ha : -(n:Int) ≤ α ∧ α ≤ n) (hb : -(n:Int) ≤ β ∧ β ≤ n) :
    -((n*B:Nat):Int) ≤ form α β r s ∧ form α β r s ≤ (n*B:Nat) := by
  have z := Nat.mul_le_mul_left n hr
  rw [Nat.mul_add] at z
  have al := Int.mul_le_mul_of_nonneg_right ha.1 (Int.ofNat_nonneg r)
  have bl := Int.mul_le_mul_of_nonneg_right hb.1 (Int.ofNat_nonneg s)
  have au := Int.mul_le_mul_of_nonneg_right ha.2 (Int.ofNat_nonneg r)
  have bu := Int.mul_le_mul_of_nonneg_right hb.2 (Int.ofNat_nonneg s)
  rw [Int.neg_mul] at al bl
  simp only [← Int.ofNat_mul] at al bl au bu
  unfold form
  omega

theorem Signature.divides (sig : Signature n D P x y i j)
    (α β : Int) (d : Int) (h : H ∣ (P:Int)) (old : H ∣ form α β x y - d) :
    H ∣ form α β i j - d := by
  have out : ∀ p q, p%P = q%P → ∀ t : Int, H ∣ t*q - t*p := by
    intro p q e t
    have up : p = p%P + P*(p/P) := by rw [Nat.add_comm,Nat.div_add_mod]
    have uq : q = q%P + P*(q/P) := by rw [Nat.add_comm,Nat.div_add_mod]
    have eq : t*q - t*p = (P:Int)*(t*(q/P:Nat) - t*(p/P:Nat)) := by
      conv => lhs; lhs; rhs; rw [uq]
      conv => lhs; rhs; rhs; rw [up]
      simp only [e,Int.ofNat_add,Int.ofNat_mul,Int.mul_add,Int.mul_sub]
      rw [Int.mul_left_comm t,Int.mul_left_comm t]
      omega
    rw [eq]
    exact Int.dvd_trans h (Int.dvd_mul_right _ _)
  have e := Int.dvd_add old (Int.dvd_add (out _ _ sig.red α) (out _ _ sig.blue β))
  unfold form at *
  rw [show α*i + β*j - d = α*x + β*y - d + (α*i - α*x + (β*j - β*y)) by omega]
  exact e

theorem Signature.nn (sig : Signature n (n*B) P x y i j)
    (hr : r+s ≤ B) (ha : -(n:Int) ≤ α ∧ α ≤ n) (hb : -(n:Int) ≤ β ∧ β ≤ n)
    (h : H ∣ (P:Int)) :
    NNmultiple H (form α β x y - form α β r s) ↔
    NNmultiple H (form α β i j - form α β r s) := by
  have := (sig.signs _ _ _ ha hb (offset hr ha hb)).2
  constructor
  · exact fun e => ⟨by have := e.1; omega, sig.divides _ _ _ h e.2⟩
  · exact fun e => ⟨by have := e.1; omega, sig.symm.divides _ _ _ h e.2⟩

theorem Signature.zero (sig : Signature n (n*B) P x y i j)
    (hr : r+s ≤ B) (ha : -(n:Int) ≤ α ∧ α ≤ n) (hb : -(n:Int) ≤ β ∧ β ≤ n) :
    form α β x y - form α β r s = 0 ↔ form α β i j - form α β r s = 0 := by
  have := sig.signs _ _ _ ha hb (offset hr ha hb)
  omega

theorem Signature.two (sig : Signature n (n*B) P x y i j)
    (hr : r+s ≤ B) (hu : a+b ≤ n) (hv : c+d ≤ n)
    (hp : 0 < det a b c d) (he : det a b c d ∣ (P:Int)) :
    Hit2 r s a b c d x y ↔ Hit2 r s a b c d i j := by
  rw [cramer_iff hp,cramer_iff hp]
  exact and_congr (sig.nn hr (by omega) (by omega) he) (sig.nn hr (by omega) (by omega) he)

end ILR.Joint
