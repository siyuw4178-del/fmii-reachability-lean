import ILR.Bounds.PeelRows
import ILR.Bounds.GraphLower

namespace ILR.Joint.Trim
open Free Bridge
variable {a b c d i j k l n m x y r s t p q Y K : Nat} {A B C D E : Row}
  {f : Nat × Nat → Nat × Nat → Nat}


theorem short_dir (z : Side x y A B) (fst : (a,b)∈A) (snd : (c,d)∈B)
    (cu : ∀ u∈A, mass A+3*(u.1+u.2) ≤ p) (cv : ∀ v∈B, mass B+3*(v.1+v.2) ≤ q)
    (g0 : p+q≤n) :
    ∃ r s, 0<r ∧ 0<s ∧ r+s≤mass A+mass B ∧ 5*(mass A+mass B)+15*(r+s)≤5*n ∧ Side r s A B := by
  have cross : ∀ i j p q, (i,j)∈A → (p,q)∈B → 0<det i j p q := by
    intro i j p q u v
    have h := z.1 _ u
    have g := z.2 _ v
    exact cut_increasing (strict_length h).1 (strict_length g).2 h g
  obtain ⟨_,_,a',b',_,u,f⟩ := extremes (S:=fun i j => (i,j)∈A) (n:=mass A)
    (fun _ _ h => ⟨(strict_length (z.1 _ h)).1,mass_ge h⟩) fst
  obtain ⟨c',d',_,_,v,_,g⟩ := extremes (S:=fun i j => (i,j)∈B) (n:=mass B)
    (fun _ _ h => ⟨(strict_length (z.2 _ h)).2,mass_ge h⟩) snd
  have cap := cu _ u
  have cap' := cv _ v
  have h := cross _ _ _ _ u v
  have := mass_ge u
  have := mass_ge v
  have pos : 0<a'*d' := by unfold det at h;rw [← Int.ofNat_mul,← Int.ofNat_mul] at h;omega
  have p : 0<a' := by
    by_cases t : a'=0
    · simp [t] at pos
    omega
  have q : 0<d' := by
    by_cases t : d'=0
    · simp [t] at pos
    omega
  refine ⟨a'+c',b'+d',by omega,by omega,by omega,by omega,?_,?_⟩
  · rintro ⟨i,j⟩ z
    have e := (f _ _ z).2
    have e' := cross _ _ _ _ z v
    simp only [det,Int.ofNat_add,Int.mul_add] at e e' ⊢;omega
  · rintro ⟨i,j⟩ z
    have e := (g _ _ z).1
    have e' := cross _ _ _ _ u z
    simp only [det,Int.ofNat_add,Int.add_mul] at e e' ⊢;omega


theorem exact_size (D : Machine) :
    D.book.length + 4 = 5*(mass D.A+mass D.B)+15*(D.x+D.y) := by
  have b := D.large
  simp only [Machine.book,chain,List.length_append,List.length_map,List.length_range,
    blossom_len,Machine.pool,slots_len,List.length_cons,List.length_nil]
  unfold Machine.M at *
  omega

/-- Any upper bound for the concrete bridge machines fitting in n vertices. -/
def Ceiling (n t : Nat) := ∀ D : Machine, D.book.length≤n → D.size≤t

theorem light (top : Ceiling n m) (pos : 0<m)
    (g : p+q≤n/5)
    (cu : ∀ u∈A, mass A+3*(u.1+u.2) ≤ p)
    (cv : ∀ v∈B, mass B+3*(v.1+v.2) ≤ q)
    (side : Side x y A B) (hn : 0<n) (hk : n<cube (k+1)) :
    Fee absolute A B (m*(n+1)^(4*square k)) := by
  by_cases empty : A=[] ∨ B=[]
  · refine ⟨1,by decide,Nat.mul_pos pos (Nat.pow_pos (Nat.succ_pos _)),?_⟩
    rcases empty with rfl|rfl <;> simp
  obtain ⟨a,b,ha⟩ := present (show A≠[] from fun h => empty (.inl h))
  obtain ⟨c,d,hb⟩ := present (show B≠[] from fun h => empty (.inr h))
  obtain ⟨r,s,pr,ps,dir,space,z⟩ := short_dir side ha hb cu cv g
  let D : Machine := ⟨A,B,r,s,pr,ps,z⟩
  have room : D.book.length≤n := by
    have h := exact_size D
    change D.book.length+4=5*(mass A+mass B)+15*(r+s) at h
    omega
  have b := top D room
  have w : clock A B r s ≤ D.size := by
    have := D.large
    exact Nat.le_trans (Nat.le_add_right _ 2) (Nat.le_mul_of_pos_left _ (by omega))
  obtain ⟨M,mp,mb,mg⟩ := recover_clock hn k (A:=A) (B:=B) (by omega) (by omega) z
  refine ⟨_, Nat.mul_pos (clock_pos z) mp, Nat.mul_le_mul (Nat.le_trans w b)
    (Nat.le_trans mb (overhead_power (Nat.le_refl _) hk)),?_⟩
  rintro ⟨a,b⟩ f ⟨c,d⟩ h
  exact Int.natAbs_dvd_natAbs.mpr (mg _ _ _ _ f h)

end ILR.Joint.Trim
