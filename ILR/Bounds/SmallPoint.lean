import ILR.Bounds.Fan

namespace ILR.Joint
variable {n C a b c d x y i j p q P : Nat} {α β X Y : Int}

/-- Preserve an integer exactly, or keep it past the same saturation threshold. -/
def Stable (C : Nat) (x y : Int) : Prop :=
  x=y ∨ ((C:Int) ≤ x ∧ (C:Int) ≤ y) ∨ (x ≤ -(C:Int) ∧ y ≤ -(C:Int))

private theorem trim (C i : Nat) (h : 0 ≤ X) :
    X*i = X*(min i C : Nat) ∨ ((C:Int) ≤ X*i ∧ (C:Int) ≤ X*(min i C : Nat)) := by
  by_cases z : X=0
  · simp [z]
  rcases Nat.le_total i C with l | l
  · left; rw [Nat.min_eq_left l]
  · right; rw [Nat.min_eq_right l]
    have hx := Int.mul_le_mul_of_nonneg_right (show 1 ≤ X by omega) (show 0 ≤ (i:Int) by omega)
    have hy := Int.mul_le_mul_of_nonneg_right (show 1 ≤ X by omega) (show 0 ≤ (C:Int) by omega)
    rw [Int.one_mul] at hx hy
    omega

private theorem trim_pos (C i j : Nat) (h : 0 ≤ X) (g : 0 ≤ Y) :
    Stable C (X*i+Y*j) (X*(min i C : Nat)+Y*(min j C : Nat)) := by
  have := Int.mul_nonneg h (show 0 ≤ (i:Int) by omega)
  have := Int.mul_nonneg g (show 0 ≤ (j:Int) by omega)
  have := Int.mul_nonneg h (show (0:Int) ≤ (min i C : Nat) by omega)
  have := Int.mul_nonneg g (show (0:Int) ≤ (min j C : Nat) by omega)
  have := trim C i h
  have := trim C j g
  unfold Stable
  omega

theorem trim_two (C i j : Nat) (h : (0 ≤ X ∧ 0 ≤ Y) ∨ (X ≤ 0 ∧ Y ≤ 0)) :
    Stable C (X*i+Y*j) (X*(min i C : Nat)+Y*(min j C : Nat)) := by
  rcases h with ⟨p,q⟩ | ⟨p,q⟩
  · exact trim_pos C i j p q
  · have t := trim_pos C i j (show 0 ≤ -X by omega) (show 0 ≤ -Y by omega)
    simp only [Int.neg_mul,Stable] at t
    unfold Stable
    omega

theorem combine (α β : Int) (a b c d i j : Nat) :
    form α β (a*i+c*j) (b*i+d*j) = form α β a b*i + form α β c d*j := by
  simp only [form,Int.ofNat_add,Int.ofNat_mul,Int.add_mul,Int.mul_add,Int.mul_assoc]
  omega

theorem compress (hn : 0 < n) (C x y : Nat) :
    ∃ X Y : Nat, X ≤ 2*n*C ∧ Y ≤ 2*n*C ∧ X ≤ x ∧ Y ≤ y ∧
      ∀ α β : Int, (-(n:Int) ≤ α ∧ α ≤ n) → (-(n:Int) ≤ β ∧ β ≤ n) →
        Stable C (form α β x y) (form α β X Y) := by
  obtain ⟨a,b,c,d,i,j,s,rfl,rfl⟩ := fan hn x y
  have cap : ∀ p q, p ≤ n → q ≤ n → p*min i C+q*min j C ≤ 2*n*C := by
    intro p q l r
    rw [Nat.mul_assoc]
    have := Nat.mul_le_mul l (Nat.min_le_right i C)
    have := Nat.mul_le_mul r (Nat.min_le_right j C)
    omega
  have dec : ∀ a b, a*min i C+b*min j C ≤ a*i+b*j :=
    fun a b => Nat.add_le_add (Nat.mul_le_mul_left a (Nat.min_le_left i C))
      (Nat.mul_le_mul_left b (Nat.min_le_left j C))
  refine ⟨_,_,cap _ _ s.1.ax s.1.bx,cap _ _ s.1.ay s.1.by',dec _ _,dec _ _,?_⟩
  intro α β h g
  rw [combine,combine]
  exact trim_two C i j (consistent s h g)

/-- Direct integer version of the small-point lemma. All bounded
    linear tests are preserved simultaneously, even their equality cases. -/
theorem small_point (hn : 0<n) (C x y : Nat) :
    ∃ X Y : Nat, X ≤ 2*n*C+2*n ∧ Y ≤ 2*n*C+2*n ∧
      ∀ α β d : Int, (-(n:Int) ≤ α ∧ α ≤ n) → (-(n:Int) ≤ β ∧ β ≤ n) →
        (-(C:Int) ≤ d ∧ d ≤ C) →
        (form α β x y ≤ d ↔ form α β X Y ≤ d) ∧
        (d ≤ form α β x y ↔ d ≤ form α β X Y) := by
  obtain ⟨X,Y,r,l,_,_,h⟩ := compress hn (C+1) x y
  rw [Nat.mul_succ] at r l
  refine ⟨X,Y,r,l,?_⟩
  intro α β d ha hb hd
  have s := h α β ha hb
  unfold Stable at s
  omega

end ILR.Joint
