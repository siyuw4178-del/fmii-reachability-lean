import ILR.Bounds.ChargePlan
/-! If a component has a blue cycle and only blue strip cycles,
the compressed distance witnesses and a disjoint family pay for it. -/
namespace ILR.Joint.Charge
open Free Reinvest Fusion
variable {a b c d i j k l m n p q r s t x y z h K Q D R L P : Nat}
  {U V U' V' X Y Z : List Nat} {A B C E M A' B' M' : Row} {G : Graph n} {u v w : Fin n} {S S' T : List (Fin n)}
open Bridge (square cube cut_floor cut_pos absolute absolute_bound largeRow big_cost row_charge)
open Kink.Thin (x_pos y_pos axis)
open Direct (bits mulbits powUp changePow doublePow)



def Pure (G : Graph n) (S : List (Fin n)) (D x y : Nat) :=
  ∀v∈S,∀c d,Circuit G v c d → Strip D c d x y → c=0
def HasBlue (G : Graph n) (S : List (Fin n)) :=
  ∃v∈S,∃d,Circuit G v 0 d

theorem blue_cover (sc : SCCBound G t) (eq : ∀z,z∈S ↔ Same G w z) (pure : Pure G S D x y)
    (blue : HasBlue G S) (rank : Ranks G u S X) :
    ∃d Y,X.length+rent (d::Y)≤S.length ∧
      (∀i∈d::Y,0<i ∧ i≤S.length) ∧ (∃v∈S,Circuit G v 0 d) ∧
      ∀P,(∀l∈d::Y,l ∣ P) → ∀v∈S,∀a b,Circuit G v a b → Strip D a b x y →
        Weld G t P v a b := by
  obtain ⟨v,hv,d,i,j,p,q,z,L,e⟩ := blue
  have g : Round G v 0 d L := ⟨i,j,p,q,z,e⟩
  obtain ⟨M,sz,hs,ne,cover⟩ := family sc rank
  cases M with
  | nil => exact (ne _ _ _ g (Round.subset eq hv g) rfl).elim
  | cons d Y =>
    refine ⟨d,Y,sz,?_,hs _ List.mem_cons_self,?_⟩
    · intro l m
      obtain ⟨u,hu,c⟩ := hs l m
      simpa using loop_size eq hu c
    intro P pay v hv a b c f
    have := pure _ hv _ _ c f
    subst a
    obtain ⟨i,j,k,l,z,R,e⟩ := c
    have g : Round G v 0 b R := ⟨i,j,k,l,z,e⟩
    exact cover _ pay _ _ _ g (Round.subset eq hv g)

theorem axis_plan (sc : SCCBound G t) (eq : ∀z,z∈S ↔ Same G w z) (pure : Pure G S D x y)
    (blue : HasBlue G S) (hx : 0<x) :
    ∃A B M X Y,Plan G S t D x y A B M X Y := by
  by_cases red : ∃v∈S,∃a b,Circuit G v a b ∧ 0<a
  · obtain ⟨u,hu,a,b,f,p⟩ := red
    obtain ⟨v,hv,i,j,g,h,rank⟩ := first eq hu f p
    obtain ⟨d,Y,bill,ok,⟨z,hz,c⟩,cv⟩ := blue_cover sc eq pure blue rank
    have pd := (ok d List.mem_cons_self).1
    rw [List.length_range] at bill
    refine ⟨[],[],[],[i],d::Y,?_,by simp [Side],by simp [Proper],by simp [Heavy],
      by simpa using h,ok,?_,fun _ k => cv _ k.blue⟩
    · simp only [mass,weight,List.map_nil,List.sum_nil,List.sum_cons];omega
    intro P k r hr
    have sr := ((eq r).mp hr).symm
    have m : 0<det i j 0 d := by
      have := Nat.mul_pos h pd
      simp only [det,←Int.ofNat_mul,Nat.mul_zero];omega
    left
    intro t
    refine ⟨i,j,0,d,⟨v,.inl (sr.trans ((eq v).mp hv)),g⟩,
      ⟨z,.inl (sr.trans ((eq z).mp hz)),c⟩,m,PairMod.of_dvd ?_⟩
    rw [det,←Int.ofNat_mul,←Int.ofNat_mul,Nat.mul_zero,Int.ofNat_zero,Int.sub_zero]
    exact Int.ofNat_dvd.mpr (k.pair _ List.mem_cons_self _ List.mem_cons_self)
  obtain ⟨u,hu,a,c⟩ := blue
  have rank : Ranks G u S [0] := by
    refine ⟨by simp,?_⟩
    intro i e
    have : i=0 := by simpa using e
    subst i
    exact ⟨u,hu,⟨_,self _ _⟩,by intros;omega⟩
  obtain ⟨d,Y,bill,ok,⟨z,hz,b⟩,cv⟩ := blue_cover sc eq pure ⟨u,hu,a,c⟩ rank
  have pd := (ok d List.mem_cons_self).1
  have m : 0<det x y 0 d := by
      have := Nat.mul_pos hx pd
      simp only [det,←Int.ofNat_mul,Nat.mul_zero];omega
  rw [rent_cons,List.length_cons,List.length_nil] at bill
  refine ⟨[],[(0,d)],[],[],Y,?_,by simp [Side,m],by simp [Proper],by simp [Heavy],
    by simp,fun l g => ok l (List.mem_cons_of_mem _ g),?_,?_⟩
  · simp only [mass,weight,List.map_nil,List.sum_nil,List.map_cons,List.sum_cons];omega
  · intro P k r hr
    right
    refine ⟨?_,fun _ _ _ _ => ⟨z,0,d,((eq _).mp hr).symm.trans ((eq _).mp hz),b,List.mem_cons_self⟩⟩
    intro i j f g
    have e : i=0 := Nat.eq_zero_of_not_pos fun t => red ⟨r,hr,i,j,f,t⟩
    subst i
    simp only [det,←Int.ofNat_mul,Nat.zero_mul] at g;omega
  intro P k
  apply cv
  intro i e
  rcases List.mem_cons.mp e with rfl|e
  · exact k.mark _ List.mem_cons_self
  exact k.blue _ e

end ILR.Joint.Charge
