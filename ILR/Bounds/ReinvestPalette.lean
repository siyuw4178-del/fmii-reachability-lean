import ILR.Bounds.ReinvestDevice
/-! A reusable demand-independent palette of right vectors. -/
namespace ILR.Joint.Reinvest
open Free
variable {a b c d i j k l m n p q r s t u v x y z h K Q D R L P : Nat} {A B C E M : Row}

theorem mass_append (A B : Row) : mass (A++B)=mass A+mass B := by
  induction A with
  | nil => simp [mass]
  | cons u l ih => simp only [mass,List.cons_append,List.map_cons,List.sum_cons] at *;omega

theorem oneColumn (g : Nat → Nat) (p : 0<x) (v : mark x y≤R) (u : ∀i, i<l → g i≤R) :
    ∃B, mass B≤l*(R+1) ∧ (∀w∈B,0<det x y w.1 w.2) ∧
        ∀i, i<l → mark x y≤g i → (1,g i)∈B := by
  induction l with
  | zero => exact ⟨[],by simp [mass],by simp,by simp⟩
  | succ l ih =>
    obtain ⟨B,b,r,k⟩ := ih (fun _ i => u _ (by omega))
    let q := max (mark x y) (g l)
    have j : q≤R := Nat.max_le.mpr ⟨v,u _ (Nat.lt_succ_self _)⟩
    refine ⟨(1,q)::B,?_,?_,?_⟩
    · simp only [mass,List.map_cons,List.sum_cons,Nat.succ_mul] at b ⊢;omega
    · intro w i
      rcases List.mem_cons.mp i with rfl|m
      · exact rightward p (Nat.le_max_left _ _)
      exact r _ m
    intro i h t
    by_cases e : i=l
    · subst i;have : q=g l := Nat.max_eq_right t
      rw [this];exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (k _ (by omega) t)

theorem grid (g : Nat → Nat → Nat) (p : 0<x) (v : mark x y≤R)
    (u : ∀i, i<j → ∀t, t<l → g i t≤R) :
    ∃B, mass B≤j*(l*(R+1)) ∧ (∀w∈B,0<det x y w.1 w.2) ∧
        ∀i, i<j → ∀t, t<l → mark x y≤g i t → (1,g i t)∈B := by
  induction j with
  | zero => exact ⟨[],by simp [mass],by simp,by simp⟩
  | succ j ih =>
    obtain ⟨B,b,r,k⟩ := ih (fun _ i => u _ (by omega))
    obtain ⟨C,c,h,t⟩ := oneColumn (g j) p v (u _ (Nat.lt_succ_self _))
    refine ⟨B++C,?_,?_,?_⟩
    · rw [mass_append,Nat.succ_mul];omega
    · intro w i;exact (List.mem_append.mp i).elim (r _) (h _)
    intro i l s f a
    apply List.mem_append.mpr
    by_cases e : i=j
    · subst i;exact .inr (t _ f a)
    exact .inl (k _ (by omega) _ f a)

def bill (Q K : Nat) := 2048*((K.log2+1)*(Q+512*K+1))

def Palette (B : Row) (x y K : Nat) :=
  (∀w∈B,0<det x y w.1 w.2) ∧
  (∀D s,4096≤D → D≤K*K → D≤s*s → ∃a b q, (1,q)∈B ∧ orient x y q a b D s)

theorem palette (hx : 0<x) (xy : x≤y) (K : Nat) :
    ∃ B, mass B≤bill (mark x y) K ∧ Palette B x y K := by
  by_cases zz : K=0
  · refine ⟨[],by simp [mass],by simp,?_⟩
    intro D s lo hi;subst K;simp at hi;omega
  have e (i : Nat) (l : i<K.log2+1) : 2^i≤K := (Nat.le_log2 zz).mp (by omega)
  have high : mark x y≤mark x y+512*K := by omega
  obtain ⟨A,ca,sa,u⟩ := grid (j:=K.log2+1) (l:=1025) (fun i t => 32*2^i-t) hx high
    (fun i l _ _ => by have := e _ l;dsimp only;omega)
  obtain ⟨B,cb,sb,v⟩ := grid (j:=K.log2+1) (l:=513)
    (fun i t => center (mark x y) K+256*2^i-t*2^i) hx high
    (fun i l _ _ => by have := e _ l;dsimp only;unfold center;omega)
  refine ⟨A++B,?_,fun _ i => (List.mem_append.mp i).elim (sa _) (sb _),?_⟩
  · rw [mass_append,bill];rw [Nat.mul_left_comm _ 1025] at ca
    rw [Nat.mul_left_comm _ 513] at cb;omega
  intro D s lo hi sz
  obtain ⟨i,r,g,h,l⟩ := level lo hi
  have sm : 2^i≤s := by
    apply Nat.le_of_not_lt
    intro z
    exact Nat.not_lt_of_le (Nat.le_trans h sz) (Nat.mul_lt_mul_of_lt_of_lt z z)
  by_cases m : mark x y≤2^i
  · obtain ⟨a,b,t,tl,w,α,β,γ,δ⟩ := broad hx xy r h l m
    have mi := (Nat.le_log2 zz).mpr g
    exact ⟨a,b,_,List.mem_append.mpr (.inl (u i (by omega) t (by omega) w)),
      α,β,Nat.le_trans γ sm,δ⟩
  obtain ⟨a,b,H,t,lH,tH,α,β,γ,δ⟩ := thin (y:=y) hx r (by omega : 0<D) l (by omega) g
  have mt := (Nat.le_log2 zz).mpr lH
  have z := Nat.mul_le_mul_right (2^H) tH
  have q : mark x y≤center (mark x y) K+256*2^H-t*2^H := by unfold center;omega
  exact ⟨a,b,_,List.mem_append.mpr (.inr (v H (by omega) t (by omega) q)),
      α,β,Nat.le_trans γ sm,δ⟩

end ILR.Joint.Reinvest
