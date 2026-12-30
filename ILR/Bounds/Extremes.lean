import ILR.Bounds.Combo

namespace ILR.Joint
variable {a b c d r s x y i j k l n D P B T : Nat}
         {S V : Nat → Nat → Prop}

theorem flip_det (a b c d : Nat) : det a b c d = -det c d a b := by
  unfold det
  rw [Int.mul_comm (a:Int) d, Int.mul_comm (b:Int) c]
  omega

theorem orientation (a b c d p q : Nat) :
    ((c:Int)+d)*det a b p q =
       ((p:Int)+q)*det a b c d + ((a:Int)+b)*det c d p q := by
  simp only [det,Int.mul_sub,Int.sub_mul,Int.add_mul,Int.mul_add,Int.mul_comm,Int.mul_assoc,Int.mul_left_comm]
  omega

theorem trans_det (mid : 0<c+d) (h : 0≤det a b c d) (g : 0≤det c d i j) :
    0 ≤ det a b i j := by
  have h' := Int.mul_nonneg (show 0≤(i:Int)+j by omega) h
  have g' := Int.mul_nonneg (show 0≤(a:Int)+b by omega) g
  have := orientation a b c d i j
  apply Int.le_of_mul_le_mul_left (a := (c:Int)+d) _ (by omega)
  rw [Int.mul_zero]
  omega

private theorem best (R : Nat → Nat → Nat → Nat → Prop)
    (total : ∀ a b c d, R a b c d ∨ R c d a b)
    (trans : ∀ a b c d i j, S c d → R a b c d → R c d i j → R a b i j)
    (hs : S x y) (L : List (Nat×Nat)) :
    ∃ a b, S a b ∧ ∀ p q, S p q → (p,q) ∈ L → R a b p q := by
  induction L with
  | nil => exact ⟨x,y,hs, by simp⟩
  | cons z L ih =>
    obtain ⟨p,q⟩ := z
    obtain ⟨a,b,h,g⟩ := ih
    by_cases e : S p q ∧ R p q a b
    · refine ⟨p,q,e.1,?_⟩
      intro i j s mem
      rcases List.mem_cons.mp mem with u|u
      · cases u; exact (total _ _ _ _).elim id id
      · exact trans _ _ _ _ _ _ h e.2 (g i j s u)
    · refine ⟨a,b,h,?_⟩
      intro i j s mem
      rcases List.mem_cons.mp mem with u|u
      · cases u
        exact (total a b p q).resolve_right (fun t => e ⟨s,t⟩)
      · exact g i j s u

theorem extremes (ok : ∀ p q, S p q → 0<p+q ∧ p+q≤n) (h : S x y) :
    ∃ a b c d, S a b ∧ S c d ∧ ∀ p q, S p q → 0≤det a b p q ∧ 0≤det p q c d := by
  have total : ∀ a b c d, 0≤det a b c d ∨ 0≤det c d a b :=
    fun a b c d => by have := flip_det a b c d; omega
  obtain ⟨a,b,left,hl⟩ := best (fun a b c d => 0≤det a b c d) total
    (fun _ _ _ _ _ _ z => trans_det (ok _ _ z).1) h (box n)
  obtain ⟨c,d,right,hr⟩ := best (fun a b c d => 0≤det c d a b) (fun a b c d => total c d a b)
    (fun _ _ _ _ _ _ z u v => trans_det (ok _ _ z).1 v u) h (box n)
  exact ⟨a,b,c,d,left,right,fun p q z =>
    ⟨hl p q z (mem_box (ok _ _ z).2),hr p q z (mem_box (ok _ _ z).2)⟩⟩

theorem positive_frame (f : ∀ p q, S p q → 0≤det a b p q ∧ 0≤det p q c d)
    (hp : 0 < det a b c d) : Frame S (det a b c d).toNat a b c d := by
  intro p q h
  obtain ⟨u,v⟩ := f p q h
  have z : first c d 0 0 p q = det p q c d ∧ second a b 0 0 p q = det a b p q := by
    simp only [first,second,det,form,Int.ofNat_zero,Int.mul_zero,Int.mul_neg,Int.neg_mul,Int.mul_comm]
    omega
  obtain ⟨e,g⟩ := cramer_back a b c d 0 0 p q
  rw [z.1,z.2, Int.ofNat_zero, Int.sub_zero, Int.mul_comm (det a b c d)] at e g
  refine ⟨(det p q c d).toNat,(det a b p q).toNat,?_⟩
  have l := Int.toNat_of_nonneg (show 0≤det a b c d by omega)
  have r := Int.toNat_of_nonneg u
  have m := Int.toNat_of_nonneg v
  rw [← l,← r,← m,← Int.ofNat_mul,← Int.ofNat_mul,← Int.ofNat_mul] at e g
  omega

theorem flat_frame (f : ∀ p q, S p q → 0≤det a b p q ∧ 0≤det p q c d)
    (hp : det a b c d = 0) (hv : 0<c+d) : Frame S (a+b) a b 0 0 := by
  intro p q h
  obtain ⟨u,v⟩ := f p q h
  have l := trans_det hv v (show 0≤det c d a b by rw [flip_det,hp]; omega)
  rw [flip_det] at l
  unfold det at l u
  rw [← Int.ofNat_mul,← Int.ofNat_mul] at l u
  refine ⟨p+q,0,?_⟩
  simp only [Nat.mul_add,Nat.mul_comm p a, Nat.mul_comm p b, Nat.mul_comm q a,
    Nat.mul_comm q b,Nat.zero_mul,Nat.add_zero]
  omega

end ILR.Joint
