import ILR.Bounds.Picker

namespace ILR.Joint.Free
abbrev Row := List (Nat × Nat)
variable {n t P D x y i j a b c d e f g h r s : Nat}
  {G : Graph n} {u v w z : Fin n} {S L : List (Fin n)}
  {A B M A' B' M' : Row}

def mass (A : Row) := (A.map (fun p => p.1+p.2)).sum
def weight (M : Row) := (M.map Prod.fst).sum

def Side (x y : Nat) (A B : Row) :=
  (∀ p∈A, 0<det p.1 p.2 x y) ∧ (∀ p∈B, 0<det x y p.1 p.2)

def Mark (G : Graph n) (u : Fin n) (A : Row) :=
  ∃ w a b, Same G u w ∧ Circuit G w a b ∧ (a,b)∈A

def Mixed (G : Graph n) (u : Fin n) (M : Row) :=
  ∃ w z a b c d k, Same G u w ∧ Same G u z ∧ Circuit G w a b ∧ Circuit G z c d ∧
    0<det a b c d ∧ (k,(det a b c d).toNat)∈M

def Chosen (G : Graph n) (u : Fin n) (x y : Nat) (A B M : Row) :=
  Mixed G u M ∨
  ((∀ a b, Circuit G u a b → 0<det a b x y → Mark G u A) ∧
   (∀ a b, Circuit G u a b → 0<det x y a b → Mark G u B))

theorem Chosen.mono (ch : Chosen G u x y A B M) (ha : A ⊆ A') (hb : B ⊆ B') (hm : M ⊆ M') :
    Chosen G u x y A' B' M' := by
  rcases ch with ⟨w,z,a,b,c,d,k,e,f,p,q,l,y⟩|⟨ca,cb⟩
  · exact Or.inl ⟨w,z,a,b,c,d,k,e,f,p,q,l,hm y⟩
  refine Or.inr ⟨?_,?_⟩
  · intro a b g p
    obtain ⟨w,i,j,f,h,s⟩ := ca a b g p
    exact ⟨w,i,j,f,h,ha s⟩
  · intro a b g p
    obtain ⟨w,i,j,f,h,s⟩ := cb a b g p
    exact ⟨w,i,j,f,h,hb s⟩

structure Pack (G : Graph n) (S : List (Fin n)) (x y : Nat) (A B M : Row) : Prop where
  cost : mass A+mass B+weight M ≤ S.length
  cut : Side x y A B
  small : ∀ p∈M, 0<p.2 ∧ p.2≤p.1*p.1
  has : ∀ u∈S, Chosen G u x y A B M

private theorem join_sum (X Y : List Nat) : (X++Y).sum = X.sum+Y.sum := by
  induction X with
  | nil => simp
  | cons x X ih => simp [ih,Nat.add_assoc]

theorem Pack.join {K : List (Fin n)} (f : Pack G S x y A B M) (g : Pack G L x y A' B' M')
    (len : S.length+L.length=K.length) (sub : ∀ u∈K, u∈S ∨ u∈L) :
    Pack G K x y (A++A') (B++B') (M++M') := by
  constructor
  · have := f.cost;have := g.cost
    simp only [mass,weight,List.map_append,join_sum] at *
    omega
  · constructor
    · intro p e
      exact (List.mem_append.mp e).elim (f.cut.1 p) (g.cut.1 p)
    · intro p e
      exact (List.mem_append.mp e).elim (f.cut.2 p) (g.cut.2 p)
  · intro p e
    exact (List.mem_append.mp e).elim (f.small p) (g.small p)
  · intro u h
    rcases sub u h with p|p
    · exact (f.has u p).mono (fun _ e => List.mem_append.mpr (Or.inl e))
        (fun _ e => List.mem_append.mpr (Or.inl e)) (fun _ e => List.mem_append.mpr (Or.inl e))
    · exact (g.has u p).mono (fun _ e => List.mem_append.mpr (Or.inr e))
        (fun _ e => List.mem_append.mpr (Or.inr e)) (fun _ e => List.mem_append.mpr (Or.inr e))

theorem same_pack (x y : Nat) (eq : ∀ z, z∈S ↔ Same G w z) :
    ∃ A B M, Pack G S x y A B M := by
  have local' := fun {u v} (hu : u∈S) (hv : v∈S) => ((eq _).mp hu).symm.trans ((eq _).mp hv)
  by_cases la : ∃ u∈S, ∃ a b, Circuit G u a b ∧ 0<det a b x y
  · obtain ⟨u,hu,a,b,cu,left⟩ := la
    have size := loop_size eq hu cu
    by_cases lb : ∃ v∈S, ∃ c d, Circuit G v c d ∧ 0<det x y c d
    · obtain ⟨v,hv,c,d,cv,right⟩ := lb
      have z := loop_size eq hv cv
      have pos := cut_increasing size.1 z.1 left right
      refine ⟨[],[],[(S.length,(det a b c d).toNat)],by simp [mass,weight],by simp [Side],?_,?_⟩
      · have le := Nat.mul_le_mul (show a≤S.length by omega) (show d≤S.length by omega)
        simp only [det,← Int.ofNat_mul] at pos ⊢
        simp;omega
      · intro t ht
        exact Or.inl ⟨u,v,a,b,c,d,S.length,local' ht hu,local' ht hv,cu,cv,pos,by simp⟩
    · refine ⟨[(a,b)],[],[],by simpa [mass,weight] using size.2,by simp [Side,left],by simp,?_⟩
      intro t ht
      exact Or.inr ⟨fun _ _ _ _ => ⟨u,a,b,local' ht hu,cu,by simp⟩,
        fun i j e p => (lb ⟨t,ht,i,j,e,p⟩).elim⟩
  by_cases lb : ∃ v∈S, ∃ c d, Circuit G v c d ∧ 0<det x y c d
  · obtain ⟨v,hv,c,d,cv,right⟩ := lb
    have sz := loop_size eq hv cv
    refine ⟨[],[(c,d)],[],by simpa [mass,weight] using sz.2,by simp [Side,right],by simp,?_⟩
    intro t ht
    exact Or.inr ⟨fun i j e p => (la ⟨t,ht,i,j,e,p⟩).elim,
      fun _ _ _ _ => ⟨v,c,d,local' ht hv,cv,by simp⟩⟩
  · refine ⟨[],[],[],by simp [mass,weight],by simp [Side],by simp,?_⟩
    intro t ht
    exact Or.inr ⟨fun i j e p => (la ⟨t,ht,i,j,e,p⟩).elim,
      fun i j e p => (lb ⟨t,ht,i,j,e,p⟩).elim⟩

theorem make_pack (x y : Nat) (cl : Closed G S) : ∃ A B M, Pack G S x y A B M := by
  suffices ∀ k : Nat, ∀ L : List (Fin n), L.length ≤ k → Closed G L → ∃ A B M, Pack G L x y A B M from
    this S.length S (Nat.le_refl _) cl
  intro k
  induction k with
  | zero =>
    intro L le _
    have eq : L=[] := List.eq_nil_of_length_eq_zero (by omega)
    subst L
    exact ⟨[],[],[],by simp [mass,weight],by simp [Side],by simp,by simp⟩
  | succ k ih =>
    intro L le h
    cases L with
    | nil => exact ⟨[],[],[],by simp [mass,weight],by simp [Side],by simp,by simp⟩
    | cons w L =>
      obtain ⟨F,R,eq,cs,sub,len,pos⟩ := split_scc h List.mem_cons_self
      obtain ⟨A,B,M,g⟩ := same_pack x y eq
      obtain ⟨A',B',M',f⟩ := ih R (by omega) cs
      exact ⟨_,_,_,g.join f len sub⟩

end ILR.Joint.Free
