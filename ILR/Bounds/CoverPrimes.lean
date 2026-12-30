import ILR.Bounds.Totient

namespace ILR.Joint.Residue
open Free Bridge Spectrum
variable {a b c d i j k l n m x y r s t p q Y : Nat} {A B : Row} {L : List Nat}

def residues (b : Nat) := (fiber b 1).map (fun x => (x,b))

theorem budget (a b : Nat) :
    mass (vertical a) + mass (residues b) ≤ 2*(a*a)+2*(b*phi b) := by
  have u := total_mass (vertical a) (k:=2*a) (by
    intro _ h;obtain ⟨i,e,rfl⟩ := List.mem_map.mp h
    have := List.mem_range.mp e;dsimp;omega)
  have v := total_mass (residues b) (k:=2*b) (by
    intro _ h;obtain ⟨i,e,rfl⟩ := List.mem_map.mp h
    have := (mem_fiber.mp e).1;dsimp;omega)
  simp only [vertical,residues,List.length_map,List.length_range,Nat.mul_left_comm _ 2] at u v
  rw [Nat.mul_comm _ b] at v
  exact Nat.add_le_add u v

theorem array_side (a b : Nat) : Side b (b+1) (vertical a) (residues b) := by
  constructor
  · intro _ h;obtain ⟨i,e,rfl⟩ := List.mem_map.mp h
    simp only [det,← Int.ofNat_mul,Nat.succ_mul,Nat.one_mul];omega
  intro _ h;obtain ⟨i,e,rfl⟩ := List.mem_map.mp h
  exact (square_side b).2 (i,b) (List.mem_map.mpr ⟨i,List.mem_range.mpr (mem_fiber.mp e).1,rfl⟩)

/-- Every prime between b and a*b is a cross determinant of a pair of these lists.
    Neither short-interval estimates nor a prime distribution theorem are used. -/
theorem fill_prime (hb : 0<b) (pr : Prime p) (big : b<p) (bound : p≤a*b) :
    ∃ i r, (i,1)∈vertical a ∧ (r,b)∈residues b ∧ det i 1 r b = p := by
  let z := p-1
  have u : z/b<a := (Nat.div_lt_iff_lt_mul hb).mpr (by unfold z;omega)
  have l := Nat.mod_lt z hb
  have f := Nat.mod_add_div z b
  let r := b-(z%b+1)
  have lt : r<b := by unfold r;omega
  have h : p+r=(z/b+1)*b := by
    rw [Nat.succ_mul,Nat.mul_comm (z/b)]
    have : z+1=p := by unfold z;omega
    unfold r;omega
  have g : r.gcd b=1 := by
    have d := Nat.gcd_dvd_right r b
    have a : r.gcd b ∣ p+r := by rw [h];exact Nat.dvd_mul_left_of_dvd d _
    have e : r.gcd b ∣ p := by
      have s := Nat.dvd_sub a (Nat.gcd_dvd_left r b)
      simpa using s
    rcases pr.2 _ e with w | w
    · exact w
    rw [w] at d
    have := Nat.le_of_dvd hb d;omega
  refine ⟨z/b+1,r,List.mem_map.mpr ⟨z/b,List.mem_range.mpr u,rfl⟩,
    List.mem_map.mpr ⟨r,mem_fiber.mpr ⟨lt,g⟩,rfl⟩,?_⟩
  unfold det
  rw [←Int.ofNat_mul,←Int.ofNat_mul,Nat.one_mul];omega

theorem cover (hb : 0<b) (ha : a≤b) (g : Across (vertical a) (residues b) m) :
    period (a*b) ∣ m * period b ^ 3 := by
  apply Binomial.covers
  intro d u v
  have sq := Nat.le_trans v (Nat.mul_le_mul_right b ha)
  by_cases z : ∀ p, Prime p → p∣d → p≤b
  · exact Nat.dvd_trans (cubed hb u sq z) (Nat.dvd_mul_left _ _)
  have : ∃ p, Prime p ∧ p∣d ∧ b<p := Classical.byContradiction
    (fun e => z (fun p q w => Nat.le_of_not_lt (fun l => e ⟨p,q,w,l⟩)))
  obtain ⟨p,pr,dv,gt⟩ := this
  obtain ⟨i,r,e,f,l⟩ := fill_prime hb pr gt (Nat.le_trans (Nat.le_of_dvd u dv) v)
  have h := g _ _ _ _ e f
  rw [l] at h
  obtain ⟨j,t⟩ := dv
  have le : j≤b := Nat.le_of_mul_le_mul_left
    (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt gt)) (t ▸ sq)) hb
  have pos : 0<j := Nat.pos_of_dvd_of_pos (by rw [t];exact Nat.dvd_mul_left _ _) u
  rw [t,Nat.pow_succ]
  exact Nat.mul_dvd_mul (Int.ofNat_dvd.mp h)
    (Nat.dvd_trans (period_dvd pos le) (Nat.dvd_mul_left _ _))

end ILR.Joint.Residue
