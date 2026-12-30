import ILR.Bounds.TrimRows

namespace ILR.Joint.Trim
open Free Bridge
variable {a b c d i j k l n m x y r s t p q Y K : Nat} {A B C D E : Row}
  {f : Nat × Nat → Nat × Nat → Nat}

theorem remain (A : Row) (r : Nat) :
    mass A < (r+1)*(mass A/(r+1)+1) := by
  have z := Nat.mod_add_div (mass A) (r+1)
  have := Nat.mod_lt (mass A) (by omega : 0<r+1)
  rw [Nat.mul_succ (r+1)]
  omega

theorem pair_size (g : mass A + mass B≤n) (r : Nat) :
    mass A/(r+1) + mass B/(r+1) ≤ n/(r+1) := by
  apply (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr
  rw [Nat.add_mul]
  exact Nat.le_trans (Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)) g

theorem skipped (h : ∀ u∈A, ∀ v∈B, 0<f u v ∧ f u v≤n*n)
    (cnt : A.length≤r) (len : mass B≤n) (hk : n<cube (k+1)) :
    Fee f A B ((n+1)^(4*r*square k)) := by
  obtain ⟨C,bc,cb,z⟩ := reduce_row k len
  obtain ⟨M,pos,le,pay⟩ := charge_line A C
    (f:=f) (n:=n) (fun _ g _ e => h _ g _ (cb e))
  have lhs : C.length ≤ 2*square k := by
    have u := quotient_le hk
    unfold square at *
    omega
  have exp := Nat.mul_le_mul lhs cnt
  have room : 2*(C.length*A.length) ≤ 4*r*square k := by
    rw [Nat.mul_right_comm 4,Nat.mul_assoc 4]
    rw [Nat.mul_assoc 2] at exp
    omega
  refine ⟨M,pos,?_,fun _ e _ g => pay _ e _ (bc g)⟩
  apply Nat.le_trans le
  rw [Nat.mul_pow, ← Nat.pow_add]
  exact Nat.le_trans (Nat.pow_le_pow_left (Nat.le_succ _) _)
    (Nat.pow_le_pow_right (by omega) (by omega))

theorem change (hk : n < cube (k+1)) (fits : n/(r+1)≤m) :
    cutValue n ≤ cutValue m ^ ((r+1)*(r+1)) * (n+1)^(8*r*square k) := by
  apply (cut_spec n).2
  intro x y A B cost side
  obtain ⟨C,E,ca,ea,cover,tc,ec⟩ := strip_row (remain A r)
  obtain ⟨D,F,db,fb,cover',td,fc⟩ := strip_row (remain B r)
  have fee := absolute_bound side cost
  have left : Fee absolute E B ((n+1)^(4*r*square k)) :=
    skipped (fun _ a => fee _ (ea a)) ec (by omega) hk
  have right : Fee (fun v u => absolute u v) F A ((n+1)^(4*r*square k)) :=
    skipped (fun _ f _ a => fee _ a _ (fb f)) fc (by omega) hk
  have useRight : Fee (fun v u => absolute u v) F C ((n+1)^(4*r*square k)) := by
    obtain ⟨M,v,g,run⟩ := right
    exact ⟨M,v,g,fun _ e _ u => run _ e _ (ca u)⟩
  have block : Fee absolute C D (cutValue m^((r+1)*(r+1))) := by
    apply grid tc td (cut_pos m)
    intro U V z w f
    exact small_cost ⟨fun _ u => side.1 _ (ca (z u)),fun _ v => side.2 _ (db (w v))⟩
      (Nat.le_trans f (Nat.le_trans (pair_size cost r) fits))
  have onB : Fee absolute C B _ := (block.flip.join useRight cover').flip
  obtain ⟨P,hp,le,pay⟩ := onB.join left cover
  refine ⟨P,hp,?_,?_⟩
  · rw [Nat.mul_assoc,← Nat.pow_add] at le
    have eq : 8*r*square k = 4*r*square k+4*r*square k := by
      rw [Nat.mul_assoc 8,Nat.mul_assoc 4];omega
    rwa [eq]
  intro a b c d h g
  exact Int.natAbs_dvd_natAbs.mp (pay _ h _ g)

set_option exponentiation.threshold 500 in
theorem shrink20 (hk : n < cube (k+1)) :
    cutValue n ≤ cutValue ((n+4)/20) ^ 400 * (n+1)^(152*square k) :=
  change (r:=19) hk (by omega)

end ILR.Joint.Trim
