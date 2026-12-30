import ILR.Bounds.ChargeCover
/-! Two ledgers: heavy items have a size at least a constant times the
cut slope, and the axes receive a one-vertex discount per blue period. -/
namespace ILR.Joint.Charge
open Free Reinvest Fusion
variable {a b c d i j k l m n p q r s t x y z h K Q D R L P : Nat}
  {U V U' V' X Y Z : List Nat} {A B C E M A' B' M' : Row} {G : Graph n} {u v w : Fin n} {S S' T : List (Fin n)}
open Bridge (square cube cut_floor cut_pos absolute absolute_bound largeRow big_cost row_charge)
open Kink.Thin (x_pos y_pos axis)
open Direct (bits mulbits powUp changePow doublePow)



def Heavy (x y : Nat) (M : Row) := ∀e∈M,y≤6*x*e.1

def Ready (G : Graph n) (u : Fin n) (x y : Nat) (A B : Row) (P : Nat) :=
  (∀v,Assist G P u v) ∨
    ((∀a b,Circuit G u a b → 0<det a b x y → Mark G u A) ∧
     (∀a b,Circuit G u a b → 0<det x y a b → Mark G u B))

theorem Ready.extend (e : Ready G u x y A B P) (l : A⊆A') (r : B⊆B') :
    Ready G u x y A' B' P := by
  rcases e with a|⟨f,h⟩
  · exact .inl a
  right
  constructor
  · intro a b q m
    obtain ⟨v,c,d,e,z,j⟩ := f _ _ q m
    exact ⟨v,c,d,e,z,l j⟩
  intro a b q m
  obtain ⟨v,c,d,e,z,j⟩ := h _ _ q m
  exact ⟨v,c,d,e,z,r j⟩

structure Paid (G : Graph n) (D x y : Nat) (A B M : Row) (X Y : List Nat) (P : Nat) : Prop where
  debt : Debt G A B M D x y P
  mark : ∀d,(0,d)∈B → d∣P
  blue : ∀d∈Y,d∣P
  pair : ∀a∈X,∀d∈Y,a*d∣P

theorem Paid.sub (f : Paid G D x y A B M X Y P) (l : A'⊆A) (r : B'⊆B) (m : M'⊆M)
    (lhs : U⊆X) (rhs : V⊆Y) :
    Paid G D x y A' B' M' U V P :=
  ⟨f.debt.sub l r m,fun _ e => f.mark _ (r e),fun _ e => f.blue _ (rhs e),
    fun _ i _ j => f.pair _ (lhs i) _ (rhs j)⟩

structure Plan (G : Graph n) (S : List (Fin n)) (t D x y : Nat) (A B M : Row)
    (X Y : List Nat) : Prop where
  cost : 3*(mass A + mass B + X.sum + rent Y) + 2*weight M ≤ 3*S.length
  cut : Side x y A B
  small : Proper M
  heavy : Heavy x y M
  red : ∀a∈X,0<a
  blue : ∀d∈Y,0<d ∧ d≤S.length
  has : ∀P,Paid G D x y A B M X Y P → ∀u∈S,Ready G u x y A B P
  border : ∀P,Paid G D x y A B M X Y P → ∀u∈S,∀a b,Circuit G u a b →
    Strip D a b x y → Weld G t P u a b

private theorem add_sum (X U : List Nat) : (X++U).sum=X.sum+U.sum := by
  induction X with
  | nil => simp
  | cons m X ih => rw [List.cons_append,List.sum_cons,List.sum_cons,ih,Nat.add_assoc]

theorem Plan.combine (g : Plan G S t D x y A B M X Y) (h : Plan G S' t D x y A' B' M' U V)
    (len : S.length+S'.length=T.length) (sub : ∀u∈T,u∈S ∨ u∈S') :
    Plan G T t D x y (A++A') (B++B') (M++M') (X++U) (Y++V) := by
  have l {α : Type} {W Z : List α} : W⊆W++Z := fun _ e => List.mem_append.mpr (Or.inl e)
  have r {α : Type} {W Z : List α} : Z⊆W++Z := fun _ e => List.mem_append.mpr (Or.inr e)
  constructor
  · have := g.cost;have := h.cost;rw [mass_append,mass_append,weight_add,add_sum,rent_add];omega
  · constructor
    · intro u i;exact (List.mem_append.mp i).elim (g.cut.1 u) (h.cut.1 u)
    intro u i;exact (List.mem_append.mp i).elim (g.cut.2 u) (h.cut.2 u)
  · intro u i;exact (List.mem_append.mp i).elim (g.small u) (h.small u)
  · intro u i;exact (List.mem_append.mp i).elim (g.heavy u) (h.heavy u)
  · intro u i;exact (List.mem_append.mp i).elim (g.red u) (h.red u)
  · intro u i
    rcases List.mem_append.mp i with a|a
    · have := g.blue u a;omega
    have := h.blue u a;omega
  · intro P k u i
    exact (sub u i).elim (fun v => (g.has _ (k.sub l l l l l) u v).extend l l)
      (fun v => (h.has _ (k.sub r r r r r) u v).extend r r)
  intro P k u i
  exact (sub u i).elim (g.border _ (k.sub l l l l l) _) (h.border _ (k.sub r r r r r) _)

theorem Plan.fromLedger (p : Ledger G S t D x y A B M) (h : Heavy x y M) :
    Plan G S t D x y A B M [] [] := by
  refine ⟨by simpa [rent] using p.budget,p.cut,p.small,h,by simp,by simp,?_,
    fun _ j => p.border _ j.debt⟩
  intro P k u i
  rcases p.has u i with m|m
  · exact .inl fun _ => m.pay k.debt.2.1
  exact .inr m

theorem Plan.pays (pk : Plan G (List.finRange n) t D x y A B M X Y)
    (sc : SCCBound G t) (hp : 0<P) (g : Paid G D x y A B M X Y P) (pair : Across A B P) :
    EdgePaid G t D P x y := by
  refine ⟨hp,fun u => pk.border P g u (by simp [List.finRange]),?_⟩
  intro u v a b c d f h _ _ z
  have left : 0<det a b x y := by
    have := z.1
    simp only [form,det,Int.neg_mul] at this ⊢;omega
  have right : 0<det x y c d := by
    have := z.2
    simp only [form,det,Int.neg_mul,Int.mul_neg,Int.mul_comm] at this ⊢;omega
  rcases pk.has P g u (by simp [List.finRange]) with m|⟨ha,_⟩
  · exact m v
  rcases pk.has P g v (by simp [List.finRange]) with m|⟨_,hb⟩
  · exact (m u).symm
  obtain ⟨w,i,j,hw,tw,pw⟩ := ha _ _ f left
  obtain ⟨z,k,l,hz,tz,pz⟩ := hb _ _ h right
  have pos := cut_increasing (tw.size sc).1 (tz.size sc).1 (pk.cut.1 _ pw) (pk.cut.2 _ pz)
  exact ⟨i,j,k,l,⟨w,.inl hw,tw⟩,⟨z,.inr hz,tz⟩,pos,
      PairMod.of_dvd (pair _ _ _ _ pw pz)⟩

end ILR.Joint.Charge
