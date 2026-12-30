import ILR.Bounds.Extremes

namespace ILR.Joint
variable {a b c d r s x y i j k l n D P B T : Nat}
         {S V : Nat → Nat → Prop}

def excess (n : Nat) := (n+1)*(n+1)*(n*(n*n))

theorem Combo.rest (g : Combo S x y) (small : ∀ p q, S p q → p+q≤n)
    (f : Frame S T a b c d) (ht : 0<T) (hle : T ≤ n*n) :
    ∃ i j k l, Combo S i j ∧ i+j ≤ excess n ∧ x=i+a*k+c*l ∧ y=j+b*k+d*l := by
  obtain ⟨i,j,k,l,z,t,h,u⟩ := bounded_rest (box n) ht f small
    (fun _ _ e => mem_box (small _ _ e)) g
  rw [box,length_cart,List.length_range] at t
  exact ⟨i,j,k,l,z,Nat.le_trans t (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left n hle)),h,u⟩

theorem Combo.patch {F : Nat → Nat → Prop}
    (g : Combo S x y) (ok : ∀ p q, S p q → 0<p+q ∧ p+q≤n)
    (hr : r+s≤B) (safe : ∀ i j, Combo S i j → F (r+i) (s+j)) :
    Patch n (B + excess n) F (r+x) (s+y) := by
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
      obtain ⟨i,j,k,l,h,cap,eq,eq'⟩ :=
        g.rest small (positive_frame f pos) (by omega) dt
      refine .two (r:=r+i) (s:=s+j) (by omega) un vn pos ⟨k,l,by omega,by omega⟩ ?_
      intro K L
      have w := safe _ _ ((h.add (.mul u K)).add (.mul v L))
      simpa only [Nat.add_assoc] using w
    · have le : n ≤ n*n := by
        have := Nat.mul_le_mul_left n (show 1≤n by omega)
        simpa using this
      obtain ⟨i,j,k,l,h,cap,eq,eq'⟩ :=
        g.rest small (flat_frame f (by omega) vp) up (by omega)
      simp only [Nat.zero_mul,Nat.add_zero] at eq eq'
      refine .one (r:=r+i) (s:=s+j) (by omega) un up ⟨k,by omega,by omega⟩ ?_
      intro K
      simpa only [Nat.add_assoc] using safe _ _ (h.add (.mul u K))
  · cases g with
    | zero => exact .base (by omega) (safe _ _ .zero)
    | step _ h => exact (ne ⟨_,_,h⟩).elim

/-- Local period certificate. The permitted period set can be chosen
    separately for each original witness, even for the same endpoint. -/
def Skeleton (G : Graph n) (U : InputSupport n) (B : Nat) := ∀ x y v,
  InputWalk G U x y v → ∃ r s i j S,
   r+s ≤ B ∧ x=r+i ∧ y=s+j ∧ Combo S i j ∧
   (∀ p q, S p q → 0<p+q ∧ p+q≤n) ∧
   (∀ a b, Combo S a b → InputWalk G U (r+a) (s+b) v)

theorem Skeleton.covered {G : Graph n} {U : InputSupport n} (sk : Skeleton G U B) :
    Covered G U (B+excess n) := by
  intro x y v w
  obtain ⟨r,s,i,j,S,h,rfl,rfl,g,ok,safe⟩ := sk _ _ _ w
  exact g.patch ok h safe

end ILR.Joint
