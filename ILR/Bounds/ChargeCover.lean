import ILR.Bounds.ChargeRank
/-! A maximal disjoint blue family fits the SCC together with a red
return if each blue length is billed at its predecessor. -/
namespace ILR.Joint.Charge
open Free Reinvest Fusion
variable {a b c d i j k l m n p q r s t x y z h K Q D R L P : Nat}
  {U V U' V' X Y Z : List Nat} {A B C E M A' B' M' : Row} {G : Graph n} {u v w : Fin n} {S S' T : List (Fin n)}
open Bridge (square cube cut_floor cut_pos absolute absolute_bound largeRow big_cost row_charge)
open Kink.Thin (x_pos y_pos axis)
open Direct (bits mulbits powUp changePow doublePow)



def rent (Y : List Nat) := (Y.map Nat.pred).sum
theorem rent_cons (b : Nat) (Y : List Nat) : rent (b::Y)=b-1+rent Y := by simp [rent]
theorem rent_add (X Y : List Nat) : rent (X++Y)=rent X+rent Y := by
  induction X with
  | nil => simp [rent]
  | cons m X ih => rw [List.cons_append,rent_cons,rent_cons,ih,Nat.add_assoc]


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



theorem drop_rank (q : Round G v 0 b T) (r : Ranks G u S X) :
    ∃ Z, X.length≤Z.length+1 ∧ Ranks G u (S.filter (fun w => !(T.contains w))) Z := by
  by_cases p : ∃k∈X,∃w∈T,MinRed G u w k
  · obtain ⟨k,hk,w,j,p⟩ := p
    refine ⟨X.erase k,by rw [List.length_erase_of_mem hk];omega, r.1.erase _,?_⟩
    intro i hi
    obtain ⟨z,hz,l⟩ := r.2 i (List.mem_of_mem_erase hi)
    have ne : z∉T := by
      intro h
      have := tied q j h p l
      subst i
      exact r.1.not_mem_erase hi
    exact ⟨z,List.mem_filter.mpr ⟨hz,by simp [ne]⟩,l⟩
  refine ⟨X,by omega,r.1,?_⟩
  intro k hk
  obtain ⟨z,hz,l⟩ := r.2 k hk
  have ne : z∉T := fun h => p ⟨k,hk,z,h,l⟩
  exact ⟨z,List.mem_filter.mpr ⟨hz,by simp [ne]⟩,l⟩

private theorem contains_src (h : Trace G u a b v T) : u∈T := by
  induction h with
  | start => simp
  | step _ _ ih => exact List.mem_cons_of_mem _ ih

theorem family (sc : SCCBound G t) (r : Ranks G u S X) :
    ∃Y,X.length+rent Y≤S.length ∧
      (∀d∈Y,∃v∈S,Circuit G v 0 d) ∧
      (∀v d L,Round G v 0 d L → L ⊆ S → Y≠[]) ∧
      ∀P,(∀d∈Y,d ∣ P) → ∀v d L,Round G v 0 d L → L ⊆ S → Weld G t P v 0 d := by
  suffices ∀ k : Nat, ∀ S : List (Fin n), ∀X,S.length≤k → Ranks G u S X →
    ∃Y,X.length+rent Y≤S.length ∧
      (∀d∈Y,∃v∈S,Circuit G v 0 d) ∧
      (∀v d L,Round G v 0 d L → L ⊆ S → Y≠[]) ∧
      ∀P,(∀d∈Y,d ∣ P) → ∀v d L,Round G v 0 d L → L ⊆ S → Weld G t P v 0 d from
    this S.length S X (Nat.le_refl _) r
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro A R len rr
    by_cases ok : ∃ v d K, Round G v 0 d K ∧ K ⊆ A
    · obtain ⟨v,d,K,q,sub⟩ := ok
      let b := fun w => K.contains w
      let S' := A.filter (fun w => !(b w))
      have less : d + S'.length ≤ A.length := by
        have i : K⊆A.filter b := by
          intro w hw
          exact List.mem_filter.mpr ⟨sub hw,by simpa [b] using hw⟩
        have := pick_sub q.size.1 i
        have := q.size.2
        have eq : (A.filter b).length + S'.length = A.length := pick_size b A
        omega
      have pos := (q.circuit.size sc).1
      obtain ⟨Z,zz,rz⟩ := drop_rank q rr
      obtain ⟨M,le,tr,_,cover⟩ := ih S'.length (by omega) S' Z (Nat.le_refl _) rz
      refine ⟨d::M,by rw [rent_cons];omega,?_,by simp,?_⟩
      · intro m hm
        rcases List.mem_cons.mp hm with rfl|h
        · obtain ⟨a,c,i,j,w,p,nd,e,_⟩ := q
          exact ⟨v,sub (contains_src p),a,c,i,j,w,K,p,nd,e,by omega,by omega⟩
        obtain ⟨w,s,h⟩ := tr _ h
        exact ⟨w,(List.mem_filter.mp s).1,h⟩
      intro P pd u b' L p sub'
      by_cases over : ∃ w∈L, w∈K
      · obtain ⟨w,h,h'⟩ := over
        exact weld_at sc p q h h' (by simp [det]) (by simpa using pd d List.mem_cons_self)
      · refine cover P (fun m h => pd m (List.mem_cons_of_mem _ h)) u b' L p ?_
        intro w hw
        have hn : w∉K := fun z => over ⟨w,hw,z⟩
        exact List.mem_filter.mpr ⟨sub' hw,by simp [b,hn]⟩
    exact ⟨[],by simpa [rent] using ranks_le rr,by simp,
      fun v d L p h => (ok ⟨v,d,L,p,h⟩).elim,fun _ _ v d L p h => (ok ⟨v,d,L,p,h⟩).elim⟩
end ILR.Joint.Charge
