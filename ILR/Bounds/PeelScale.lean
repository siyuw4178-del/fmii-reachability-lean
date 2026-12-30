import ILR.Bounds.PeelLight

namespace ILR.Joint.Trim
open Free Bridge
variable {a b c d i j k l n m x y r s t p q Y K : Nat} {A B C D E : Row}
  {f : Nat × Nat → Nat × Nat → Nat}


/-- Two groups of ≤3 removed endpoints pay for a short separating direction.
    The bridge machine itself has 5 vertices per unit of remaining mass. -/
theorem compare5 (hn : 0<n) (hk : n<cube (k+1)) (pos : 0<m) (top : Ceiling n m) :
    cutValue (n/5) ≤ m*(n+1)^(28*square k) := by
  apply (cut_spec (n/5)).2
  intro x y A B cost side
  obtain ⟨C,E,ca,ea,cover,ec,lc,cu⟩ := peel A 3
  obtain ⟨D,F,db,fb,cover',fc,ld,cv⟩ := peel B 3
  have fee := absolute_bound side (show mass A+mass B≤n by omega)
  have left : Fee absolute E B ((n+1)^(4*3*square k)) :=
    skipped (fun _ a => fee _ (ea a)) ec (by omega) hk
  have right : Fee (fun v u => absolute u v) F A ((n+1)^(4*3*square k)) :=
    skipped (fun _ f _ a => fee _ a _ (fb f)) fc (by omega) hk
  have useRight : Fee (fun v u => absolute u v) F C ((n+1)^(4*3*square k)) := by
    obtain ⟨M,v,g,run⟩ := right
    exact ⟨M,v,g,fun _ e _ u => run _ e _ (ca u)⟩
  have block := light top pos cost cu cv (x:=x) (y:=y)
    ⟨fun _ h => side.1 _ (ca h),fun _ h => side.2 _ (db h)⟩ hn hk
  have onB : Fee absolute C B _ := (useRight.join block.flip cover').flip
  obtain ⟨P,hp,le,pay⟩ := left.join onB cover
  refine ⟨P,hp,?_,?_⟩
  · rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.mul_left_comm, ← Nat.pow_add] at le
    exact Nat.le_trans le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
  intro a b c d h g
  exact Int.natAbs_dvd_natAbs.mp (pay _ h _ g)

theorem direct25 (hn : 0<n) (hk : n<cube (k+1)) (pos : 0<m) (top : Ceiling n m) :
    cutValue n ≤ m^25 * (n+1)^(732*square k) := by
  have h := compare5 hn hk pos top
  have r := Nat.le_trans (change (r:=4) hk (Nat.le_refl _))
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h _))
  rw [Nat.mul_pow,←Nat.pow_mul,Nat.mul_assoc,←Nat.pow_add] at r
  rw [Nat.mul_right_comm 28] at r
  exact Nat.le_trans r (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))

theorem scaled (r : Nat) (l : threshold (732*(r+1))≤n) (u : threshold (22*r)≤n)
    (lo : cutValue n ≤ m^25 * (n+1)^(732*square (cubeRoot n)))
    (hi : m ≤ cutValue n * (n+1)^(9*square (cubeRoot n)+13)) :
    cutValue n^r ≤ m^(25*(r+1)) ∧ m^r ≤ cutValue n^(r+1) := by
  refine ⟨thin_cancel r (cut_pos n) lo (thin_absorb _ l),?_⟩
  have z := Nat.pow_le_pow_left hi r
  rw [Nat.mul_pow] at z
  rw [Nat.pow_succ]
  apply Nat.le_trans z
  apply Nat.mul_le_mul_left
  have := square_len (cubeRoot n)
  exact Nat.le_trans (Nat.pow_le_pow_left
    (Nat.pow_le_pow_right (by omega) (by omega : 9*square (cubeRoot n)+13≤22*square (cubeRoot n))) _)
    (thin_absorb _ u)

end ILR.Joint.Trim
