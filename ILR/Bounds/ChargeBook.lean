import ILR.Bounds.ChargeWide
/-! Construct the complete height-aware plan from maximal components. -/
namespace ILR.Joint.Charge
open Free Reinvest Fusion
variable {a b c d i j k l m n p q r s t x y z h K Q D R L P : Nat}
  {U V U' V' X Y Z : List Nat} {A B C E M A' B' M' : Row} {G : Graph n} {u v w : Fin n} {S S' T : List (Fin n)}
open Bridge (square cube cut_floor cut_pos absolute absolute_bound largeRow big_cost row_charge)
open Kink.Thin (x_pos y_pos axis)
open Direct (bits mulbits powUp changePow doublePow)


structure Book (G : Graph n) (S : List (Fin n)) (t D x y : Nat) (A B M : Row) : Prop
    extends Ledger G S t D x y A B M where
  routed : Heavy x y M

theorem mixed (sc : SCCBound G t) (par : ParallelAt G D x y)
    (eq : ∀z,z∈S ↔ Same G w z) (fat : Fat G S D x y) (hu : u∈S) (cv : Circuit G u a b)
    (hv : v∈S) (cw : Circuit G v c d) (left : 0≤det a b x y) (right : 0≤det x y c d)
    (strict : 0<det a b x y ∨ 0<det x y c d) :
    ∃A B M, Book G S t D x y A B M := by
  obtain ⟨M,m,ro,l,dv⟩ := all_debt sc par eq fat
  have w0 := loop_size eq hu cv
  have v0 := loop_size eq hv cw
  have pos : 0<det a b c d := by
    have h := orientation a b x y c d
    have el := Int.mul_nonneg (show 0≤(c:Int)+d by omega) left
    have er := Int.mul_nonneg (show 0≤(a:Int)+b by omega) right
    apply Classical.byContradiction;intro e
    have := Int.mul_le_mul_of_nonneg_left (show det a b c d ≤ 0 by omega)
      (show 0 ≤ (x:Int)+y by omega)
    rw [Int.mul_zero] at this
    rcases strict with g|g
    · have := Int.mul_pos (show 0<(c:Int)+d by omega) g;omega
    · have := Int.mul_pos (show 0<(a:Int)+b by omega) g;omega
  have sm : 0<(det a b c d).toNat ∧ (det a b c d).toNat≤S.length*S.length := by
    have le := Nat.mul_le_mul (show a≤S.length by omega) (show d≤S.length by omega)
    simp only [det,← Int.ofNat_mul] at pos ⊢
    omega
  refine ⟨[],[],(S.length,(det a b c d).toNat)::M,?_,?_⟩
  case refine_2 =>
    intro z i
    rcases List.mem_cons.mp i with rfl|i
    · exact fat.2 _ hv _ _ cw right
    exact ro _ i
  refine ⟨?_,by simp [Side],?_,?_,?_⟩
  · simp only [mass,weight,List.map_nil,List.map_cons,List.sum_cons,List.sum_nil] at *;omega
  · intro s h
    rcases List.mem_cons.mp h with rfl|h
    · exact sm
    exact m _ h
  · intro z hz
    have f := ((eq z).mp hz).symm
    exact Or.inl ⟨u,v,a,b,c,d,S.length,f.trans ((eq u).mp hu),f.trans ((eq v).mp hv),
      cv,cw,pos,List.mem_cons_self⟩
  intro P p
  exact dv P p.1 (fun _ i => p.2.1 _ (List.mem_cons_of_mem _ i))


theorem solo (sc : SCCBound G t) (par : ParallelAt G D x y)
    (eq : ∀z,z∈S ↔ Same G w z) (fat : Fat G S D x y) (hu : u∈S) (c : Circuit G u a b)
    (pick : Strip D a b x y ∨ ¬∃v∈S,∃i j,Circuit G v i j ∧ Strip D i j x y) :
    ∃M, Proper M ∧ Heavy x y M ∧ a+b+2*weight M≤S.length ∧
      ∀P,60∣P → (∀e∈M,e.2∣P) → (Strip D a b x y → a+b∣P) →
        ∀v∈S,∀i j,Circuit G v i j → Strip D i j x y → Weld G t P v i j := by
  rcases pick with f|f
  · obtain ⟨M,s,q,l,g⟩ := leftover sc par eq fat hu c f
    exact ⟨M,s,q,l,fun P k p j => g P k p (j f)⟩
  exact ⟨[],by simp [Proper],by simp [Heavy],by simpa [weight] using (loop_size eq hu c).2,
    fun _ _ _ _ v hv i j e st => (f ⟨v,hv,i,j,e,st⟩).elim⟩

theorem signed (sc : SCCBound G t) (par : ParallelAt G D x y)
    (eq : ∀z,z∈S ↔ Same G w z) (fat : Fat G S D x y) (hu : u∈S) (c : Circuit G u a b)
    (pick : Strip D a b x y ∨ ¬∃v∈S,∃i j,Circuit G v i j ∧ Strip D i j x y)
    (lz : ¬∃v∈S,∃i j,Circuit G v i j ∧ 0<det i j x y)
    (rz : 0<det x y a b) :
    ∃A B M, Book G S t D x y A B M := by
  obtain ⟨M,m,r,l,dv⟩ := solo sc par eq fat hu c pick
  refine ⟨[],[(a,b)],M,⟨?_,by simp [Side,rz],m,?_,?_⟩,r⟩
  · simp only [mass,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil];omega
  · intro v h
    exact Or.inr ⟨fun i j f p => (lz ⟨v,h,i,j,f,p⟩).elim,
      fun _ _ _ _ => ⟨u,a,b,((eq _).mp h).symm.trans ((eq u).mp hu),c,List.mem_cons_self⟩⟩
  intro P f
  exact dv _ f.1 f.2.1 (f.2.2 a b (.inr List.mem_cons_self) ⟨u,c⟩)

theorem positive (sc : SCCBound G t) (par : ParallelAt G D x y)
    (eq : ∀z,z∈S ↔ Same G w z) (fat : Fat G S D x y) (hu : u∈S) (c : Circuit G u a b)
    (pick : Strip D a b x y ∨ ¬∃v∈S,∃i j,Circuit G v i j ∧ Strip D i j x y)
    (lz : 0<det a b x y)
    (rz : ¬∃v∈S,∃i j,Circuit G v i j ∧ 0<det x y i j) :
    ∃A B M, Book G S t D x y A B M := by
  obtain ⟨M,m,r,l,dv⟩ := solo sc par eq fat hu c pick
  refine ⟨[(a,b)],[],M,⟨?_,by simp [Side,lz],m,?_,?_⟩,r⟩
  · simp only [mass,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil];omega
  · intro v h
    exact Or.inr ⟨fun _ _ _ _ => ⟨u,a,b,((eq _).mp h).symm.trans ((eq u).mp hu),c,List.mem_cons_self⟩,
      fun i j f p => (rz ⟨v,h,i,j,f,p⟩).elim⟩
  intro P f
  exact dv _ f.1 f.2.1 (f.2.2 a b (.inl List.mem_cons_self) ⟨u,c⟩)

theorem localBook (sc : SCCBound G t) (par : ParallelAt G D x y)
    (eq : ∀z,z∈S ↔ Same G w z) (fat : Fat G S D x y) :
    ∃A B M, Book G S t D x y A B M := by
  by_cases left : ∃u∈S,∃a b,Circuit G u a b ∧ 0<det a b x y
  · obtain ⟨u,hu,a,b,c,l⟩ := left
    by_cases right : ∃v∈S,∃i j,Circuit G v i j ∧ 0<det x y i j
    · obtain ⟨v,hv,i,j,e,r⟩ := right
      exact mixed sc par eq fat hu c hv e (Int.le_of_lt l) (Int.le_of_lt r) (.inl l)
    by_cases strip : ∃v∈S,∃i j,Circuit G v i j ∧ Strip D i j x y
    · obtain ⟨v,hv,i,j,e,st⟩ := strip
      by_cases p : 0<det i j x y
      · exact positive sc par eq fat hv e (.inl st) p right
      exact mixed sc par eq fat hu c hv e (Int.le_of_lt l) (by rw [flip_det];omega) (.inl l)
    exact positive sc par eq fat hu c (.inr strip) l right
  by_cases right : ∃v∈S,∃i j,Circuit G v i j ∧ 0<det x y i j
  · obtain ⟨v,hv,i,j,e,r⟩ := right
    by_cases strip : ∃u∈S,∃a b,Circuit G u a b ∧ Strip D a b x y
    · obtain ⟨u,hu,a,b,c,st⟩ := strip
      by_cases p : 0<det x y a b
      · exact signed sc par eq fat hu c (.inl st) left p
      exact mixed sc par eq fat hu c hv e (by rw [flip_det];omega) (Int.le_of_lt r) (.inr r)
    exact signed sc par eq fat hv e (.inr strip) left r
  obtain ⟨M,m,r,l,dv⟩ := all_debt sc par eq fat
  refine ⟨[],[],M,⟨?_,by simp [Side],m,?_,?_⟩,r⟩
  · simp only [mass,List.map_nil,List.sum_nil];omega
  · intro v h
    exact Or.inr ⟨fun i j f p => (left ⟨v,h,i,j,f,p⟩).elim,
      fun i j f p => (right ⟨v,h,i,j,f,p⟩).elim⟩
  intro P f
  exact dv _ f.1 f.2.1


theorem branch (sc : SCCBound G t) (par : ParallelAt G D x y) (eq : ∀z,z∈S ↔ Same G w z)
    (hx : 0<x) (hy : 2*D<y) : ∃A B M X Y, Plan G S t D x y A B M X Y := by
  rcases dichotomy par eq hy with ⟨blue,pure⟩|fat
  · exact axis_plan sc eq pure blue hx
  obtain ⟨A,B,M,p⟩ := localBook sc par eq fat
  exact ⟨A,B,M,[],[],Plan.fromLedger p.toLedger p.routed⟩

theorem ledger (sc : SCCBound G t) (par : ParallelAt G D x y) (cl : Closed G S)
    (hx : 0<x) (hy : 2*D<y) : ∃A B M X Y, Plan G S t D x y A B M X Y := by
  suffices ∀ k : Nat, ∀ L : List (Fin n), L.length ≤ k → Closed G L →
    ∃ A B M X Y, Plan G L t D x y A B M X Y from this S.length S (Nat.le_refl _) cl
  have emp : Plan G [] t D x y [] [] [] [] [] :=
    ⟨by simp [mass,weight,rent],by simp [Side],by simp [Proper],by simp [Heavy],
      by simp,by simp,by simp,by simp⟩
  intro k
  induction k with
  | zero =>
    intro L le _
    have e : L=[] := List.eq_nil_of_length_eq_zero (by omega)
    exact ⟨[],[],[],[],[],e.symm ▸ emp⟩
  | succ k ih =>
    intro L le h
    cases L with
    | nil => exact ⟨[],[],[],[],[],emp⟩
    | cons w L =>
      obtain ⟨F,R,eq,cs,sub,len,pos⟩ := split_scc h List.mem_cons_self
      obtain ⟨A,B,M,X,Y,g⟩ := branch sc par eq hx hy
      obtain ⟨A',B',M',X',Y',f⟩ := ih R (by omega) cs
      exact ⟨_,_,_,_,_,g.combine f len sub⟩

end ILR.Joint.Charge
