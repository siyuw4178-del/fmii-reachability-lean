import ILR.Bounds.Loss
namespace ILR.Joint.Bridge
open Free
variable {a b c d i j k l n m x y r s : Nat} {A B : Row}

theorem shorten (z : Side x y A B) (fst : (a,b)∈A) (snd : (c,d)∈B) :
    ∃ r s, 0<r ∧ 0<s ∧ r+s≤mass A+mass B ∧ Side r s A B := by
  have cross : ∀ i j p q, (i,j)∈A → (p,q)∈B → 0<det i j p q := by
    intro i j p q u v
    have h := z.1 _ u
    have g := z.2 _ v
    exact cut_increasing (strict_length h).1 (strict_length g).2 h g
  obtain ⟨_,_,a',b',_,u,f⟩ := extremes (S:=fun i j => (i,j)∈A) (n:=mass A)
    (fun _ _ h => ⟨(strict_length (z.1 _ h)).1,mass_ge h⟩) fst
  obtain ⟨c',d',_,_,v,_,g⟩ := extremes (S:=fun i j => (i,j)∈B) (n:=mass B)
    (fun _ _ h => ⟨(strict_length (z.2 _ h)).2,mass_ge h⟩) snd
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
  refine ⟨a'+c',b'+d',by omega,by omega,by omega,?_,?_⟩
  · rintro ⟨i,j⟩ z
    have e := (f _ _ z).2
    have e' := cross _ _ _ _ z v
    simp only [det,Int.ofNat_add,Int.mul_add] at e e' ⊢;omega
  · rintro ⟨i,j⟩ z
    have e := (g _ _ z).1
    have e' := cross _ _ _ _ u z
    simp only [det,Int.ofNat_add,Int.add_mul] at e e' ⊢;omega

def Valid (n : Nat) (A B : Row) (x y : Nat) :=
  A≠[] ∧ B≠[] ∧ mass A+mass B≤n ∧ 0<x ∧ 0<y ∧ x+y≤mass A+mass B ∧ Side x y A B

theorem unit_valid (h : 2≤n) : Valid n [(1,0)] [(0,1)] 1 1 := by
  simp [Valid,mass,Side,det,h]

theorem present (w : A≠[]) : ∃ a b, (a,b)∈A := by
  cases A with
  | nil => contradiction
  | cons q _ => exact ⟨q.1,q.2,List.mem_cons_self⟩

theorem convert (h : 2≤n) (sz : mass A+mass B≤n) (z : Side x y A B) :
    ∃ U V r s, Valid n U V r s ∧ ∀ P, Across U V P → Across A B P := by
  by_cases em : A=[] ∨ B=[]
  · refine ⟨_,_,_,_,unit_valid h,?_⟩
    rcases em with rfl|rfl <;> simp [Across]
  have ea : A≠[] := fun e => em (.inl e)
  have eb : B≠[] := fun e => em (.inr e)
  obtain ⟨a,b,f⟩ := present ea
  obtain ⟨c,d,g⟩ := present eb
  obtain ⟨r,s,pr,ps,le,u⟩ := shorten z f g
  exact ⟨A,B,r,s,⟨ea,eb,sz,pr,ps,le,u⟩,fun _ e => e⟩

/-- Some nonempty array with a short separating direction realizes the
    arithmetic cut extremum. No maximizer or tie-breaking oracle is assumed. -/
theorem optimal (h : 2≤n) :
    ∃ A B x y, Valid n A B x y ∧
      ∀ P, 0<P → Across A B P → cutValue n ≤ P := by
  apply Classical.byContradiction
  intro bad
  have small : CutEnvelope n (cutValue n-1) := by
    intro i j X Y sz z
    obtain ⟨U,V,p,q,v,f⟩ := convert h sz z
    have fail : ¬∀ P, 0<P → Across U V P → cutValue n ≤ P :=
      fun succ => bad ⟨U,V,p,q,v,succ⟩
    apply Classical.byContradiction
    intro g
    exact fail fun P pp a => Nat.le_of_not_lt fun p' => g ⟨P,pp,by omega,f P a⟩
  have := (cut_spec n).2 _ small
  obtain ⟨P,p,b,_⟩ := (cut_spec n).1 0 0 [] [] (by simp [mass]) (by simp [Side])
  omega

/-- This is a lower bound for the arithmetic waiting time, not yet a bound
    on the reachability index of a fully constructed matrix system. -/
theorem lower_clock (h : 2≤n) (k : Nat) :
    ∃ A B x y P, Valid n A B x y ∧ 0<P ∧ P ≤ cutValue n ∧
      cutValue n ≤ P*overhead n k ∧ ¬openPair A B x y P ∧
      ∀ t, 0<t → t<P → openPair A B x y t := by
  obtain ⟨A,B,x,y,v,f⟩ := optimal h
  obtain ⟨_,_,sz,_,_,l,z⟩ := v
  obtain ⟨M,p,b,g⟩ := recover_clock (by omega : 0<n) k sz (by omega) z
  obtain ⟨u,e,t⟩ := first_clear z
  have low := f _ (Nat.mul_pos u p) g
  exact ⟨A,B,x,y,_,⟨by assumption,by assumption,sz,by assumption,by assumption,l,z⟩,
    u,clock_upper sz z,Nat.le_trans low (Nat.mul_le_mul_left _ b),e,t⟩

end ILR.Joint.Bridge
