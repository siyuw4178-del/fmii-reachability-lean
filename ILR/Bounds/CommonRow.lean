import ILR.Bounds.PrimeVolume

namespace ILR.Joint.Volume
open Free Spectrum
variable {a b c d i j k l n m x y r s t p q Y : Nat} {A B : Row} {L S : List Nat}

theorem coord_one (f : Nat × Nat → Nat) (h : ∀ u∈A, 0<f u)
    (e : coord f A=A.length) : ∀ u∈A, f u=1 := by
  induction A with
  | nil => simp
  | cons t A ih =>
    have l := h _ List.mem_cons_self
    have p := fun u (w : u∈A) => h _ (List.mem_cons_of_mem _ w)
    have z := coord_le f p
    have g : f t+coord f A=A.length+1 := e
    intro u k
    rcases List.mem_cons.mp k with rfl|m
    · omega
    exact ih p (by omega) _ m

theorem coord_unique (f : Nat × Nat → Nat) (h : A.length=1) :
    ∀ u∈A, f u=coord f A := by
  cases A with
  | nil => contradiction
  | cons u A =>
    have : A=[] := by simp at h; exact h
    simp [this,coord]

theorem Clean.factor_row (h : Clean n Y A B L)
    (a : Yc A=A.length) (b : X B=B.length)
    (shape : A.length=1 ∨ B.length=1) :
    ∃ k, (k=X A ∨ k=Yc B) ∧ ∀ d∈allDets A B, k∣d+1 := by
  have g : ∀ u∈A, ∀ v∈B, (wedge u v).toNat+1=u.1*v.2 := by
    intro u l v f
    have s := coord_one Prod.snd h.left a _ l
    have t := coord_one Prod.fst h.right b _ f
    obtain ⟨x,y,p⟩ := h.cut
    have q := p.1 _ l
    have z := p.2 _ f
    have w := cut_increasing (strict_length q).1 (strict_length z).2 q z
    simp only [wedge,det,←Int.ofNat_mul,s,t,Nat.one_mul] at w ⊢
    omega
  rcases shape with e|e
  · refine ⟨X A,.inl rfl,?_⟩
    intro _ w
    obtain ⟨u,f,z⟩ := List.mem_flatMap.mp w
    obtain ⟨v,p,rfl⟩ := List.mem_map.mp z
    change _∣(wedge u v).toNat+1
    rw [g _ f _ p,coord_unique Prod.fst e _ f]
    exact Nat.dvd_mul_right _ _
  refine ⟨Yc B,.inr rfl,?_⟩
  intro _ w
  obtain ⟨u,f,z⟩ := List.mem_flatMap.mp w
  obtain ⟨v,p,rfl⟩ := List.mem_map.mp z
  change _∣(wedge u v).toNat+1
  rw [g _ f _ p,coord_unique Prod.snd e _ p]
  exact Nat.dvd_mul_left _ _

theorem shape_two (lo : 2≤a*b) (u : a≤x) (v : b≤y) (bound : x+y≤3) :
    x=a ∧ y=b ∧ x+y=3 ∧ (a=1 ∨ b=1) := by
  have p : 0<a := by
    by_cases f : a=0
    · simp [f] at lo
    omega
  have q : 0<b := by
    by_cases f : b=0
    · simp [f] at lo
    omega
  have e : 3≤a+b := by
    by_cases h : a=1 ∧ b=1
    · simp [h.1,h.2] at lo
    omega
  omega

theorem mid (l : 44≤a*b) (g : a+b≤14) : 5≤a ∧ a≤9 := by
  have helper : ∀ i j : Nat, 44≤i*j → i+j≤14 → 5≤i := by
    intro i j u v
    apply Nat.le_of_not_lt
    intro f
    by_cases h : i≤3
    · have := Nat.mul_le_mul h (show j≤14 by omega);omega
    have := Nat.mul_le_mul (show i≤4 by omega) (show j≤10 by omega);omega
  have := helper a b l g
  have := helper b a (by rw [Nat.mul_comm];exact l) (by omega)
  omega

end ILR.Joint.Volume
