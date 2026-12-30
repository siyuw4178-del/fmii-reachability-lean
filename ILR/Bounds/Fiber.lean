import ILR.Bounds.Primitive

namespace ILR.Joint.Residue
open Free Bridge Spectrum
variable {a b c d i j k l n m x y r s t p q Y : Nat} {A B : Row} {L : List Nat}

/-- Residues modulo b with exact gcd k, including residue zero. -/
def fiber (b k : Nat) := (List.range b).filter (fun x => decide (x.gcd b=k))
def phi (b : Nat) := (fiber b 1).length

theorem mem_fiber : x ∈ fiber b k ↔ x < b ∧ x.gcd b = k := by
  simp [fiber]

theorem remainder (h : k∣b) (f : x.gcd b=1) :
    ((k*x)%b).gcd b = k := by
  rw [←Nat.gcd_rec,Nat.gcd_comm]
  obtain ⟨z,rfl⟩ := h
  have g := Nat.gcd_dvd_gcd_of_dvd_right x (Nat.dvd_mul_left z k)
  rw [f] at g
  rw [Nat.gcd_mul_left,Nat.eq_one_of_dvd_one g,Nat.mul_one]

def liftList (b k : Nat) (L : List Nat) : List Nat :=
  (List.range k).flatMap (fun i => L.map (fun r => r+b*i))

theorem lift_size (b k : Nat) (L : List Nat) :
    (liftList b k L).length = k*L.length := by
  induction k with
  | zero => simp [liftList]
  | succ k ih =>
    unfold liftList at *
    rw [List.range_succ,List.flatMap_append,List.length_append,ih,Nat.succ_mul]
    simp

theorem map_nodup (h : L.Nodup) (hk : 0<k) :
    (L.map (k*·)).Nodup := by
  apply List.pairwise_map.mpr
  exact List.Pairwise.imp (fun ne eq => ne (Nat.mul_left_cancel hk eq)) h

/-- For k|b, each residue of gcd exactly k has at most k primitive preimages
    under multiplication by k on residues modulo b. -/
theorem charge (hb : 0<b) (h : k∣b) : phi b ≤ k*(fiber b k).length := by
  have hk := Nat.pos_of_dvd_of_pos h hb
  rw [←lift_size b k]
  have z := map_nodup (L:=fiber b 1) (filtered _ List.nodup_range) hk
  have sub : (fiber b 1).map (k*·) ⊆ liftList b k (fiber b k) := by
    intro u hu
    obtain ⟨x,f,rfl⟩ := List.mem_map.mp hu
    obtain ⟨l,e⟩ := mem_fiber.mp f
    exact List.mem_flatMap.mpr ⟨k*x/b,List.mem_range.mpr
      ((Nat.div_lt_iff_lt_mul hb).mpr (Nat.mul_lt_mul_of_pos_left l hk)),
      List.mem_map.mpr ⟨k*x%b,mem_fiber.mpr ⟨Nat.mod_lt _ hb,remainder h e⟩,
        Nat.mod_add_div _ _⟩⟩
  have g := len_sub z sub
  rwa [List.length_map] at g

end ILR.Joint.Residue
