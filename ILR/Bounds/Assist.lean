import ILR.Bounds.Cut

namespace ILR.Joint.Free
variable {n D B P a b c d e f g h x y i j r s k l : Nat} {H X Y : Int}

theorem shift (sig : Signature n (n*B) P x y i j)
    (hp : 0<det a b c d) (pay : PairMod P a b c d) :
    ∃ k l : Int, (i:Int)-x=a*k+c*l ∧ (j:Int)-y=b*k+d*l := by
  have u : det a b c d ∣ first c d x y i j := by
    exact sig.transport _ pay.z (by rw [Int.neg_mul];exact Int.dvd_neg.mpr pay.w) (by simp)
  have v : det a b c d ∣ second a b x y i j := by
    exact sig.transport _ (by rw [Int.neg_mul];exact Int.dvd_neg.mpr pay.v) pay.u (by simp)
  obtain ⟨k,u⟩ := u
  obtain ⟨l,v⟩ := v
  obtain ⟨red,blue⟩ := cramer_back a b c d x y i j
  rw [u,v,Int.mul_left_comm,Int.mul_left_comm (c:Int),← Int.mul_add] at red
  rw [u,v,Int.mul_left_comm,Int.mul_left_comm (d:Int),← Int.mul_add] at blue
  exact ⟨k,l,Int.eq_of_mul_eq_mul_left (by omega) red.symm,
    Int.eq_of_mul_eq_mul_left (by omega) blue.symm⟩

/-- Reduce signed coefficients mod the ORIGINAL determinant. -/
theorem signed_residue (h : 0<H) (k : Int) :
    ∃ u : Nat, u ≤ H.toNat ∧ H ∣ k-u := by
  have z := Int.emod_nonneg k (show H ≠ 0 by omega)
  have l := Int.emod_lt_of_pos k h
  refine ⟨(k%H).toNat,by omega,?_⟩
  rw [Int.toNat_of_nonneg z]
  exact ⟨k/H, by have := Int.emod_add_ediv k H; omega⟩

theorem adjust {k l : Int} {p q : Nat} (h : 0<H)
    (eq : (i:Int)-x=a*k+c*l) (m : H ∣ k-p) (n : H ∣ l-q) :
    H ∣ (i:Int)-x-↑(a*p+r*H.toNat+(c*q+s*H.toNat) : Nat) := by
  rw [eq]
  have f := Int.dvd_trans m (Int.dvd_mul_left (a:Int) _)
  have g := Int.dvd_trans n (Int.dvd_mul_left (c:Int) _)
  have z := Int.dvd_sub (Int.dvd_add f g) (Int.dvd_add (Int.dvd_mul_left (r:Int) H)
    (Int.dvd_mul_left (s:Int) H))
  simp only [Int.ofNat_add,Int.ofNat_mul,Int.toNat_of_nonneg (Int.le_of_lt h)]
  simp only [Int.mul_sub] at z
  rwa [show (a:Int)*k+c*l-(a*p+r*H+(c*q+s*H)) =
    (a*k-a*p+(c*l-c*q))-(r*H+s*H) by omega]

theorem translate (α β : Int) {p q : Nat}
    (A : H ∣ (i:Int)-x-p) (B : H ∣ (j:Int)-y-q)
    (h : H ∣ form α β x y - form α β r s) :
    H ∣ form α β i j - form α β (r+p) (s+q) := by
  have t := Int.dvd_add h (Int.dvd_add (Int.dvd_trans A (Int.dvd_mul_left α _))
    (Int.dvd_trans B (Int.dvd_mul_left β _)))
  rw [show form α β i j - form α β (r+p) (s+q) =
    form α β x y - form α β r s + (α*(i-x-p:Int)+β*(j-y-q:Int)) by
    simp only [form,Int.ofNat_add,Int.mul_sub,Int.mul_add]; omega]
  exact t

end ILR.Joint.Free
