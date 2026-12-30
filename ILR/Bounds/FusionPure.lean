import ILR.Bounds.FusionLedger
/-! A pure component with a nonzero cut sign pays for one representative.
Only additional disjoint strip cycles are charged to its residue. -/
namespace ILR.Joint.Fusion
open Free Reinvest
variable {a b c d i j k l m n p q r s t x y z h K Q D R L P : Nat}
  {A B C E M A' B' M' : Row} {G : Graph n} {u v w : Fin n} {S S' T : List (Fin n)}

private theorem pick_size (p : Fin n → Bool) (S : List (Fin n)) :
    (S.filter p).length + (S.filter (fun x => !(p x))).length = S.length := by
  induction S with
  | nil => rfl
  | cons w S ih => cases h : p w <;> simp [List.filter,h] <;> omega

private theorem pick_sub (h : T.Nodup) (sub : T ⊆ S) : T.length ≤ S.length := by
  induction T generalizing S with
  | nil => simp
  | cons t T ih =>
    obtain ⟨notin,nd⟩ := List.nodup_cons.mp h
    have : T ⊆ S.erase t := by
      intro w hw
      have ne : w≠t := by intro e; subst w; contradiction
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem _ hw))
    have s := ih nd this
    have mem := sub (List.mem_cons_self)
    have := List.length_pos_of_mem mem
    rw [List.length_erase_of_mem mem] at s
    rw [List.length_cons]
    omega


theorem after_mark (sc : SCCBound G t) (par : ParallelAt G D x y)
    (eq : ∀z,z∈S ↔ Same G w z) (hu : u∈S) (c : Circuit G u a b) (strip : Strip D a b x y) :
    ∃M, Proper M ∧ a+b+2*weight M≤S.length ∧
      ∀P,60∣P → (∀e∈M,e.2∣P) → a+b∣P →
        ∀v∈S,∀i j,Circuit G v i j → Strip D i j x y → Weld G t P v i j := by
  obtain ⟨i,j,r,s,z,K,cf⟩ := c
  have q : Round G u a b K := ⟨i,j,r,s,z,cf⟩
  let p := fun w => K.contains w
  let R := S.filter (fun w => !(p w))
  have less : a+b+R.length≤S.length := by
    have sub : K⊆S.filter p := by
      intro h i
      exact List.mem_filter.mpr ⟨Round.subset eq hu q i,by simpa [p] using i⟩
    have := pick_sub q.size.1 sub
    have := q.size.2
    have e : (S.filter p).length + R.length = S.length := pick_size p S
    omega
  obtain ⟨X,d,g,l⟩ := pick_border sc par R
  obtain ⟨M,m,le,k⟩ := shrink X g
  refine ⟨M,m,by omega,?_⟩
  intro P sm dv paid v hv a' b' cv st
  obtain ⟨i',j',r',s',z',Y,cf'⟩ := cv
  have f : Round G v a' b' Y := ⟨i',j',r',s',z',cf'⟩
  by_cases over : ∃w∈Y,w∈K
  · obtain ⟨w,h,h'⟩ := over
    exact weld_at sc f q h h' (par _ _ _ _ _ _ f.circuit q.circuit st strip) paid
  refine l P (k _ sm dv) v _ _ Y f ?_ st
  intro w hw
  have hn : w∉K := fun z => over ⟨w,hw,z⟩
  exact List.mem_filter.mpr ⟨Round.subset eq hv f hw,by simp [p,hn]⟩

theorem pure (sc : SCCBound G t) (par : ParallelAt G D x y)
    (eq : ∀z,z∈S ↔ Same G w z) (hu : u∈S) (c : Circuit G u a b) (strip : Strip D a b x y)
    (col : ∀v∈S,∀i j,Circuit G v i j → det a b i j=0) :
    ∃A B M, Ledger G S t D x y A B M := by
  have t1 := (loop_size eq hu c).1
  have mv : ∀v∈S,∀i j,Circuit G v i j →
       (0<det i j x y → 0<det a b x y) ∧ (0<det x y i j → 0<det x y a b) := by
    intro v h i j q
    have g := orientation a b i j x y
    rw [col _ h _ _ q,Int.mul_zero,Int.zero_add] at g
    have v1 := (loop_size eq h q).1
    constructor
    · intro h
      apply Int.lt_of_mul_lt_mul_left (a:=(i:Int)+j) _ (by omega)
      rw [Int.mul_zero,g];exact Int.mul_pos (by omega) h
    rw [flip_det x y i j,flip_det x y a b]
    intro h
    apply Int.lt_of_mul_lt_mul_left (a:=(i:Int)+j) _ (by omega)
    rw [Int.mul_zero,Int.mul_neg,g,←Int.mul_neg];exact Int.mul_pos (by omega) h
  have mk : ∀v∈S,Mark G v [(a,b)] :=
    fun _ h => ⟨u,a,b,((eq _).mp h).symm.trans ((eq u).mp hu),c,List.mem_cons_self⟩
  obtain ⟨M,m,l,dv⟩ := after_mark sc par eq hu c strip
  by_cases left : 0<det a b x y
  · have notR : ¬0<det x y a b := by rw [flip_det];omega
    refine ⟨[(a,b)],[],M,?_,by simp [Side,left],m,?_,?_⟩
    · simp only [mass,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil];omega
    · intro v h
      exact Or.inr ⟨fun _ _ _ _ => mk _ h,fun _ _ l p => (notR ((mv _ h _ _ l).2 p)).elim⟩
    intro P f
    exact dv _ f.1 f.2.1 (f.2.2 a b (.inl List.mem_cons_self) ⟨u,c⟩ strip)
  by_cases right : 0<det x y a b
  · refine ⟨[],[(a,b)],M,?_,by simp [Side,right],m,?_,?_⟩
    · simp only [mass,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil];omega
    · intro v h
      exact Or.inr ⟨fun _ _ l p => (left ((mv _ h _ _ l).1 p)).elim,fun _ _ _ _ => mk _ h⟩
    intro P f
    exact dv _ f.1 f.2.1 (f.2.2 a b (.inr List.mem_cons_self) ⟨u,c⟩ strip)
  obtain ⟨M',m',l',dv'⟩ := charge_all sc par eq
  refine ⟨[],[],M',?_,by simp [Side],m',?_,?_⟩
  · simp only [mass,List.map_nil,List.sum_nil];omega
  · intro v h
    exact Or.inr ⟨fun _ _ l p => (left ((mv _ h _ _ l).1 p)).elim,
      fun _ _ l p => (right ((mv _ h _ _ l).2 p)).elim⟩
  intro P f
  exact dv' _ f.1 f.2.1

end ILR.Joint.Fusion
