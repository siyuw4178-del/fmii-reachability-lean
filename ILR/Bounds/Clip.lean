import ILR.Bounds.Route

/-! Cut the two unimodular coefficients in their own residue classes,
    rather than dividing the point by P first. The modulus now adds to
    the threshold; it does not multiply it. -/
namespace ILR.Joint
variable {n D P i j a b x y : Nat} {X Y : Int}

def clip (D P i : Nat) := if i≤D then i else D+1+(i-(D+1))%P

theorem clip_spec (hp : 0<P) (D i : Nat) :
    clip D P i ≤ i ∧ clip D P i ≤ D+P ∧
    (i=clip D P i ∨ D<clip D P i) ∧ ∃ q, i=clip D P i+P*q := by
  unfold clip
  split
  · exact ⟨by omega,by omega,Or.inl rfl,0,by simp⟩
  · have := Nat.mod_lt (i-(D+1)) hp
    have := Nat.mod_add_div (i-(D+1)) P
    exact ⟨by omega,by omega,Or.inr (by omega), (i-(D+1))/P,by omega⟩

private theorem clip_stable (hp : 0<P) (D i : Nat) (h : 0 ≤ X) :
    X*i = X*clip D P i ∨ ((D:Int) < X*i ∧ (D:Int) < X*clip D P i) := by
  obtain ⟨u,_,e,_⟩ := clip_spec hp D i
  by_cases z : X=0
  · simp [z]
  rcases e with eq|s
  · exact Or.inl (congrArg (fun w : Nat => X*w) eq)
  have hx := Int.mul_le_mul_of_nonneg_right (show 1 ≤ X by omega) (Int.ofNat_nonneg i)
  have hy := Int.mul_le_mul_of_nonneg_right (show 1 ≤ X by omega)
    (Int.ofNat_nonneg (clip D P i))
  rw [Int.one_mul] at hx hy
  omega

private theorem clip_positive (hp : 0<P) (D i j : Nat) (h : 0 ≤ X) (g : 0 ≤ Y) :
    Stable (D+1) (X*i+Y*j) (X*clip D P i + Y*clip D P j) := by
  have := Int.mul_nonneg h (Int.ofNat_nonneg i)
  have := Int.mul_nonneg g (Int.ofNat_nonneg j)
  have := Int.mul_nonneg h (Int.ofNat_nonneg (clip D P i))
  have := Int.mul_nonneg g (Int.ofNat_nonneg (clip D P j))
  have := clip_stable hp D i h
  have := clip_stable hp D j g
  unfold Stable
  omega

theorem clip_two (hp : 0<P) (D i j : Nat) (h : (0 ≤ X ∧ 0 ≤ Y) ∨ (X ≤ 0 ∧ Y ≤ 0)) :
    Stable (D+1) (X*i+Y*j) (X*clip D P i+Y*clip D P j) := by
  rcases h with ⟨p,q⟩ | ⟨p,q⟩
  · exact clip_positive hp D i j p q
  · have t := clip_positive hp D i j (show 0 ≤ -X by omega) (show 0 ≤ -Y by omega)
    simp only [Int.neg_mul,Stable] at t
    unfold Stable
    omega

theorem clip_coord (hp : 0<P) (D i j : Nat) (ha : a≤n) (hb : b≤n) :
    a*clip D P i + b*clip D P j ≤ a*i + b*j ∧
    a*clip D P i + b*clip D P j ≤ 2*n*(D+P) ∧
    (a*i+b*j)%P = (a*clip D P i+b*clip D P j)%P := by
  obtain ⟨l,r,_,q,e⟩ := clip_spec hp D i
  obtain ⟨l',r',_,p,f⟩ := clip_spec hp D j
  refine ⟨Nat.add_le_add (Nat.mul_le_mul_left a l) (Nat.mul_le_mul_left b l'),?_,?_⟩
  · have := Nat.mul_le_mul ha r
    have := Nat.mul_le_mul hb r'
    rw [Nat.mul_assoc]
    omega
  · have h : a*i+b*j = a*clip D P i+b*clip D P j+P*(a*q+b*p) := by
      conv => lhs; rw [e,f]
      rw [Nat.mul_add,Nat.mul_add,Nat.mul_add P,Nat.mul_left_comm a P,Nat.mul_left_comm b P]
      omega
    rw [h,Nat.add_mul_mod_self_left]

theorem clip_point (hn : 0<n) (hp : 0<P) (D x y : Nat) :
    ∃ i j, i ≤ x ∧ j ≤ y ∧ i+j ≤ 4*n*(D+P) ∧ Signature n D P x y i j := by
  obtain ⟨a,b,c,d,i,j,s,rfl,rfl⟩ := fan hn x y
  obtain ⟨u,v,z⟩ := clip_coord hp D i j s.1.ax s.1.bx
  obtain ⟨u',v',z'⟩ := clip_coord hp D i j s.1.ay s.1.by'
  refine ⟨_,_,u,u',?_,z,z',?_⟩
  · rw [Nat.mul_assoc] at v v' ⊢
    omega
  intro α β d ha hb hd
  rw [combine,combine]
  have := clip_two hp D i j (consistent s ha hb)
  unfold Stable at *
  omega

end ILR.Joint
