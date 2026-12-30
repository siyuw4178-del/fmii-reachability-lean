import ILR.Bounds.ReinvestGraph
/-! SCCs with parallel strip traffic are either represented by one paid mark and
the disjoint remainder, or are charged as mixed, regardless of their cut signs. -/
namespace ILR.Joint.Fusion
open Free Reinvest
variable {a b c d i j k l m n p q r s t x y z h K Q D R L P : Nat}
  {A B C E M A' B' M' : Row} {G : Graph n} {u v w : Fin n} {S S' T : List (Fin n)}

theorem weight_add (M M' : Row) : weight (M++M') = weight M + weight M' := by
  induction M with
  | nil => simp [weight]
  | cons u l ih => simp only [weight,List.cons_append,List.map_cons,List.sum_cons] at *;omega

/-- A strip obligation uses at most half the length.  60 pays lengths below six. -/
theorem shrink (X : List Nat) (hp : ∀s∈X,0<s) :
    ∃M, Proper M ∧ 2*weight M≤X.sum ∧
      ∀P,60∣P → (∀e∈M,e.2∣P) → ∀s∈X,s∣P := by
  induction X with
  | nil => exact ⟨[],by simp [Proper],by simp [weight],by simp⟩
  | cons s X ih =>
    obtain ⟨M,ok,c,e⟩ := ih (fun _ i => hp _ (List.mem_cons_of_mem _ i))
    have pos := hp s List.mem_cons_self
    rw [List.sum_cons]
    by_cases lo : s<6
    · refine ⟨M,ok,by omega,?_⟩
      intro P r m i l
      rcases List.mem_cons.mp l with rfl|l
      · apply Nat.dvd_trans _ r
        rcases (show i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 by omega) with e|e|e|e|e <;> rw [e] <;> decide
      exact e _ r m _ l
    have sz : s≤s/2*(s/2) := by
      have t := Nat.mul_le_mul_left (s/2) (show 3≤s/2 by omega)
      omega
    refine ⟨(s/2,s)::M,?_,?_,?_⟩
    · intro z k
      rcases List.mem_cons.mp k with rfl|k
      · exact ⟨pos,sz⟩
      exact ok _ k
    · simp only [weight,List.map_cons,List.sum_cons] at *;omega
    intro P r m i l
    rcases List.mem_cons.mp l with rfl|l
    · exact m _ List.mem_cons_self
    exact e _ r (fun _ i => m _ (List.mem_cons_of_mem _ i)) _ l

/-- A universal fee, independent of the chosen point, for the folded list. -/
def Debt (G : Graph n) (A B M : Row) (D x y P : Nat) :=
    60∣P ∧ (∀e∈M,e.2∣P) ∧
    ∀c d,(c,d)∈A ∨ (c,d)∈B → (∃v,Circuit G v c d) → Strip D c d x y → c+d∣P

theorem Debt.sub (e : Debt G A B M D x y P) (a : A'⊆A) (b : B'⊆B) (m : M'⊆M) :
    Debt G A' B' M' D x y P :=
  ⟨e.1,fun _ i => e.2.1 _ (m i),fun _ _ s => e.2.2 _ _ (s.imp (fun i => a i) (fun i => b i))⟩

structure Ledger (G : Graph n) (S : List (Fin n)) (t D x y : Nat) (A B M : Row) : Prop where
  budget : 3*(mass A + mass B)+2*weight M ≤ 3*S.length
  cut : Side x y A B
  small : Proper M
  has : ∀u∈S,Chosen G u x y A B M
  border : ∀P,Debt G A B M D x y P → ∀u∈S,∀a b,Circuit G u a b → Strip D a b x y → Weld G t P u a b

theorem Ledger.combine (g : Ledger G S t D x y A B M) (h : Ledger G S' t D x y A' B' M')
    (len : S.length+S'.length=T.length) (sub : ∀u∈T,u∈S ∨ u∈S') :
    Ledger G T t D x y (A++A') (B++B') (M++M') := by
  have l {X Y : Row} : X⊆X++Y := fun _ e => List.mem_append.mpr (Or.inl e)
  have r {X Y : Row} : Y⊆X++Y := fun _ e => List.mem_append.mpr (Or.inr e)
  constructor
  · have := g.budget;have := h.budget;rw [mass_append,mass_append,weight_add];omega
  · constructor
    · intro u i;exact (List.mem_append.mp i).elim (g.cut.1 u) (h.cut.1 u)
    · intro u i;exact (List.mem_append.mp i).elim (g.cut.2 u) (h.cut.2 u)
  · intro u i;exact (List.mem_append.mp i).elim (g.small u) (h.small u)
  · intro u i
    exact (sub u i).elim (fun v => (g.has u v).mono l l l) (fun v => (h.has u v).mono r r r)
  intro P k u i
  exact (sub u i).elim (g.border _ (k.sub l l l) _) (h.border _ (k.sub r r r) _)

theorem Round.subset (eq : ∀z,z∈S ↔ Same G w z) (hu : u∈S) (c : Free.Round G u a b T) :
    T⊆S := by
  obtain ⟨p,q,i,j,v,f,nd,e,rfl,rfl⟩ := c
  intro z hz
  obtain ⟨_,_,_,_,_,_,h,_,_,g,_⟩ := f.both nd hz
  exact (eq z).mpr (((eq u).mp hu).trans ⟨⟨_,_,h.walk⟩,⟨_,_,e.append g.walk⟩⟩)

theorem charge_all (sc : SCCBound G t) (par : ParallelAt G D x y)
    (eq : ∀z,z∈S ↔ Same G w z) :
    ∃M, Proper M ∧ 2*weight M≤S.length ∧
      ∀P,60∣P → (∀e∈M,e.2∣P) → ∀u∈S,∀a b,Circuit G u a b → Strip D a b x y → Weld G t P u a b := by
  obtain ⟨X,b,p,l⟩ := pick_border sc par S
  obtain ⟨M,m,a,k⟩ := shrink X p
  refine ⟨M,m,by omega,?_⟩
  intro P six z u i a b cu st
  obtain ⟨a,b,r,s,v,L,cr⟩ := cu
  exact l P (k _ six z) u _ _ L ⟨a,b,r,s,v,cr⟩
    (Round.subset eq i ⟨a,b,r,s,v,cr⟩) st

end ILR.Joint.Fusion
