import ILR.Bounds.LocalModulus

namespace ILR.Joint
variable {n m t B P a b c d x y i j r s : Nat} {S F : Nat → Nat → Prop}

/-- Only the periods of this actual witness need common moduli. -/
structure Pays (S : Nat → Nat → Prop) (P : Nat) : Prop where
  one : ∀ a b, S a b → Nat.gcd a b ∣ P
  two : ∀ a b c d, S a b → S c d → 0 < det a b c d → PairMod P a b c d

theorem Combo.move_exact (g : Combo S x y) (hn : 0<n)
    (ok : ∀ p q, S p q → 0<p+q ∧ p+q≤n) (pay : Pays S P)
    (hr : r+s≤B) (safe : ∀ i j, Combo S i j → F (r+i) (s+j))
    (sig : Signature n (n*(B+excess n)) P (r+x) (s+y) i j) : F i j := by
  by_cases ne : ∃ p q, S p q
  · obtain ⟨p,q,z⟩ := ne
    obtain ⟨a,b,c,d,u,v,f⟩ := extremes ok z
    obtain ⟨up,un⟩ := ok _ _ u
    obtain ⟨vp,vn⟩ := ok _ _ v
    have small := fun p q h => (ok p q h).2
    have de := (f _ _ v).1
    by_cases pos : 0 < det a b c d
    · have le := Nat.mul_le_mul (show a≤n by omega) (show d≤n by omega)
      have dt : (det a b c d).toNat ≤ n*n := by
        unfold det; rw [← Int.ofNat_mul,← Int.ofNat_mul]; omega
      obtain ⟨e,l,k,h,res,cap,eq,eq'⟩ :=
        g.rest small (positive_frame f pos) (by omega) dt
      obtain ⟨K,L,rfl,rfl⟩ := sig.pair (r:=r+e) (s:=s+l) (by omega) un vn pos
        (pay.two _ _ _ _ u v pos) ⟨k,h,by omega,by omega⟩
      simpa only [Nat.add_assoc] using safe _ _ ((res.add (.mul u K)).add (.mul v L))
    · have le : n ≤ n*n := by simpa using Nat.mul_le_mul_left n (show 1≤n by omega)
      obtain ⟨e,l,k,h,res,cap,eq,eq'⟩ :=
        g.rest small (flat_frame f (by omega) vp) up (by omega)
      simp only [Nat.zero_mul,Nat.add_zero] at eq eq'
      obtain ⟨K,rfl,rfl⟩ := sig.single (r:=r+e) (s:=s+l) (by omega) un up
        (pay.one _ _ u) ⟨k,by omega,by omega⟩
      simpa only [Nat.add_assoc] using safe _ _ (res.add (.mul u K))
  · cases g with
    | zero =>
      obtain ⟨rfl,rfl⟩ := sig.base hn (by omega)
      exact safe _ _ .zero
    | step _ h => exact (ne ⟨_,_,h⟩).elim

end ILR.Joint
