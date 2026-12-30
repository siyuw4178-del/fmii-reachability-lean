import ILR.Bounds.ChargeAxis
/-! In the complementary case every strip length and weak crossing
component has size at least a fixed fraction of the slope. -/
namespace ILR.Joint.Charge
open Free Reinvest Fusion
variable {a b c d i j k l m n p q r s t x y z h K Q D R L P : Nat}
  {U V U' V' X Y Z : List Nat} {A B C E M A' B' M' : Row} {G : Graph n} {u v w : Fin n} {S S' T : List (Fin n)}
open Bridge (square cube cut_floor cut_pos absolute absolute_bound largeRow big_cost row_charge)
open Kink.Thin (x_pos y_pos axis)
open Direct (bits mulbits powUp changePow doublePow)



def Fat (G : Graph n) (S : List (Fin n)) (D x y : Nat) :=
  (∀v∈S,∀i j,Circuit G v i j → Strip D i j x y → y≤2*x*(i+j)) ∧
  (∀v∈S,∀i j,Circuit G v i j → 0≤det x y i j → y≤6*x*S.length)

theorem dichotomy (par : ParallelAt G D x y) (eq : ∀z,z∈S ↔ Same G w z) (hy : 2*D<y) :
    (HasBlue G S ∧ Pure G S D x y) ∨ Fat G S D x y := by
  by_cases good : HasBlue G S ∧ Pure G S D x y
  · exact .inl good
  have high : ∀v∈S,∀i j,Circuit G v i j → Strip D i j x y → y≤2*x*(i+j) := by
    intro v hv i j c st
    have p : 0<i := by
      by_cases z : i=0
      · subst i
        have q := (loop_size eq hv c).1
        apply False.elim
        refine good ⟨⟨v,hv,j,c⟩,?_⟩
        intro u hu a b e l
        have := par _ _ _ _ _ _ e c l st
        simp only [det,←Int.ofNat_mul,Nat.mul_zero,Int.ofNat_zero,Int.sub_zero] at this
        by_cases t : a=0
        · exact t
        have := Nat.mul_pos (show 0<a by omega) (show 0<j by omega);omega
      omega
    have := Nat.le_mul_of_pos_left y p
    have := Nat.mul_le_mul_left x (show j≤i+j by omega)
    have l := st.2
    simp only [form,Int.neg_mul,←Int.ofNat_mul] at l
    rw [Nat.mul_comm j x] at l
    rw [Nat.mul_assoc 2]
    omega
  right
  refine ⟨high,?_⟩
  intro v hv i j c right
  by_cases z : i=0
  · subst i
    apply Classical.byContradiction
    intro h
    refine good ⟨⟨v,hv,j,c⟩,?_⟩
    intro u hu a b e l
    have := high _ hu _ _ e l
    have := Nat.mul_le_mul_left x (loop_size eq hu e).2
    rw [Nat.mul_assoc 2] at *
    rw [Nat.mul_assoc 6] at h;omega
  have := Nat.le_mul_of_pos_left y (show 0<i by omega)
  have sz := (loop_size eq hv c).2
  have := Nat.mul_le_mul_left x (show j≤S.length by omega)
  simp only [det,←Int.ofNat_mul] at right
  rw [Nat.mul_comm y i] at right
  rw [Nat.mul_assoc 6];omega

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


def Coverage (G : Graph n) (t D x y : Nat) (S : List (Fin n)) :=
  ∃ M : List Nat, M.sum ≤ S.length ∧ (∀ m∈M, 0<m ∧ y≤2*x*m) ∧
    ∀ P, (∀ m∈M, m ∣ P) → ∀ u a b L, Round G u a b L → L ⊆ S →
      Strip D a b x y → y≤2*x*(a+b) → Weld G t P u a b

theorem pick_long (sc : SCCBound G t) (par : ParallelAt G D x y) (S : List (Fin n)) :
    Coverage G t D x y S := by
  suffices ∀ k : Nat, ∀ L : List (Fin n), L.length≤k → Coverage G t D x y L from
    this S.length S (Nat.le_refl _)
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro T tk
    by_cases ok : ∃ v c d K, Round G v c d K ∧ K ⊆ T ∧ Strip D c d x y ∧ y≤2*x*(c+d)
    · obtain ⟨v,c,d,K,q,sub,strip,wide⟩ := ok
      let b := fun w => K.contains w
      let R := T.filter (fun w => !(b w))
      have less : c+d + R.length ≤ T.length := by
        have i : K⊆T.filter b := by
          intro w hw
          exact List.mem_filter.mpr ⟨sub hw,by simpa [b] using hw⟩
        have := pick_sub q.size.1 i
        have := q.size.2
        have eq : (T.filter b).length + R.length = T.length := pick_size b T
        omega
      have := (q.circuit.size sc).1
      obtain ⟨M,le,pos,cover⟩ := ih R.length (by omega) R (Nat.le_refl _)
      refine ⟨(c+d)::M,by rw [List.sum_cons];omega,?_,?_⟩
      · intro m hm
        rcases List.mem_cons.mp hm with rfl|h
        · exact ⟨by assumption,wide⟩
        exact pos _ h
      intro P pd u a b' L p sub' stripe high
      by_cases over : ∃ w∈L, w∈K
      · obtain ⟨w,h,h'⟩ := over
        exact weld_at sc p q h h' (par _ _ _ _ _ _ p.circuit q.circuit stripe strip)
          (pd _ List.mem_cons_self)
      · refine cover P (fun m h => pd m (List.mem_cons_of_mem _ h)) u a b' L p ?_ stripe high
        intro w hw
        have hn : w∉K := fun z => over ⟨w,hw,z⟩
        exact List.mem_filter.mpr ⟨sub' hw,by simp [b,hn]⟩
    exact ⟨[],by simp,by simp,fun _ _ u a b L p s h high => (ok ⟨u,a,b,L,p,s,h,high⟩).elim⟩

theorem shorten (x y : Nat) (X : List Nat) (hp : ∀s∈X,0<s ∧ y≤2*x*s) :
    ∃M, Proper M ∧ Heavy x y M ∧ 2*weight M≤X.sum ∧
      ∀P,60∣P → (∀e∈M,e.2∣P) → ∀s∈X,s∣P := by
  induction X with
  | nil => exact ⟨[],by simp [Proper],by simp [Heavy],by simp [weight],by simp⟩
  | cons s X ih =>
    obtain ⟨M,ok,ro,c,e⟩ := ih (fun _ i => hp _ (List.mem_cons_of_mem _ i))
    obtain ⟨pos,large⟩ := hp s List.mem_cons_self
    rw [List.sum_cons]
    by_cases lo : s<6
    · refine ⟨M,ok,ro,by omega,?_⟩
      intro P r m i l
      rcases List.mem_cons.mp l with rfl|l
      · apply Nat.dvd_trans _ r
        rcases (show i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 by omega) with e|e|e|e|e <;> rw [e] <;> decide
      exact e _ r m _ l
    have sz : s≤s/2*(s/2) := by
      have t := Nat.mul_le_mul_left (s/2) (show 3≤s/2 by omega)
      omega
    refine ⟨(s/2,s)::M,?_,?_,?_,?_⟩
    · intro z k
      rcases List.mem_cons.mp k with rfl|k
      · exact ⟨pos,sz⟩
      exact ok _ k
    · intro z k
      rcases List.mem_cons.mp k with rfl|k
      · have le := Nat.mul_le_mul_left (2*x) (show s≤3*(s/2) by omega)
        have eq : 2*x*(3*(s/2))=6*x*(s/2) := by
          rw [←Nat.mul_assoc,Nat.mul_right_comm 2 x 3]
        exact Nat.le_trans large (Nat.le_trans le (Nat.le_of_eq eq))
      exact ro _ k
    · simp only [weight,List.map_cons,List.sum_cons] at *;omega
    intro P r m i l
    rcases List.mem_cons.mp l with rfl|l
    · exact m _ List.mem_cons_self
    exact e _ r (fun _ i => m _ (List.mem_cons_of_mem _ i)) _ l


theorem all_debt (sc : SCCBound G t) (par : ParallelAt G D x y)
    (eq : ∀z,z∈S ↔ Same G w z) (fat : Fat G S D x y) :
    ∃M, Proper M ∧ Heavy x y M ∧ 2*weight M≤S.length ∧
      ∀P,60∣P → (∀e∈M,e.2∣P) → ∀u∈S,∀a b,Circuit G u a b → Strip D a b x y → Weld G t P u a b := by
  obtain ⟨X,b,p,l⟩ := pick_long sc par S
  obtain ⟨M,m,ro,a,k⟩ := shorten x y X p
  refine ⟨M,m,ro,by omega,?_⟩
  intro P six z u i a b cu st
  obtain ⟨a,b,r,s,v,L,cr⟩ := cu
  exact l P (k _ six z) u _ _ L ⟨a,b,r,s,v,cr⟩
    (Round.subset eq i ⟨a,b,r,s,v,cr⟩) st (fat.1 _ i _ _ ⟨a,b,r,s,v,L,cr⟩ st)


theorem leftover (sc : SCCBound G t) (par : ParallelAt G D x y)
    (eq : ∀z,z∈S ↔ Same G w z) (fat : Fat G S D x y) (hu : u∈S) (c : Circuit G u a b) (strip : Strip D a b x y) :
    ∃M, Proper M ∧ Heavy x y M ∧ a+b+2*weight M≤S.length ∧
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
  obtain ⟨X,d,g,l⟩ := pick_long sc par R
  obtain ⟨M,m,ro,le,k⟩ := shorten x y X g
  refine ⟨M,m,ro,by omega,?_⟩
  intro P sm dv paid v hv a' b' cv st
  obtain ⟨i',j',r',s',z',Y,cf'⟩ := cv
  have f : Round G v a' b' Y := ⟨i',j',r',s',z',cf'⟩
  by_cases over : ∃w∈Y,w∈K
  · obtain ⟨w,h,h'⟩ := over
    exact weld_at sc f q h h' (par _ _ _ _ _ _ f.circuit q.circuit st strip) paid
  refine l P (k _ sm dv) v _ _ Y f ?_ st (fat.1 _ hv _ _ f.circuit st)
  intro w hw
  have hn : w∉K := fun z => over ⟨w,hw,z⟩
  exact List.mem_filter.mpr ⟨Round.subset eq hv f hw,by simp [p,hn]⟩


end ILR.Joint.Charge
