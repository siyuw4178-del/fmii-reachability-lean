import ILR.Bounds.FusionGraph
/-! An additional charge is either a product of two short lengths or
it supplies a nonzero component on both sides of the angular cut. -/
namespace ILR.Joint.Hinge
open Free Reinvest Fusion
variable {a b c d i j k l m n p q r s t x y z h K Q D R L P : Nat}
  {A B C E M A' B' M' : Row} {G : Graph n} {u v w : Fin n} {S S' T : List (Fin n)}
open Bridge (square cube cut_floor cut_pos absolute absolute_bound largeRow big_cost row_charge)
open Kink.Thin (x_pos y_pos axis)
open Direct (bits mulbits powUp changePow doublePow)


def Short (s D : Nat) := ∃p q, p≤3*s ∧ q≤3*s ∧ D=p*q
def Shape (x y s D : Nat) := Short s D ∨ (y≤x*s ∧ x≤y*s)
def Routed (x y : Nat) (M : Row) := ∀e∈M,Shape x y e.1 e.2

theorem Routed.flip (r : Routed x y M) : Routed y x M := by
  intro e i
  exact (r _ i).imp_right And.symm

theorem shape (la : a+b≤s) (lb : c+d≤s)
    (left : 0≤det a b x y) (right : 0≤det x y c d) :
    Shape x y s (det a b c d).toNat := by
  by_cases hz : b=0 ∨ c=0
  · refine .inl ⟨a,d,by omega,by omega,?_⟩
    rcases hz with rfl|rfl <;> simp only [det,←Int.ofNat_mul,Nat.zero_mul,Nat.mul_zero,Int.ofNat_zero,Int.mul_zero,Int.zero_mul,Int.sub_zero,Int.toNat_ofNat]
  have m := Nat.le_mul_of_pos_right y (show 0<c by omega)
  have f := Nat.le_mul_of_pos_left x (show 0<b by omega)
  have g := Nat.mul_le_mul_left x (show d≤s by omega)
  have h := Nat.mul_le_mul_right y (show a≤s by omega)
  simp only [det,←Int.ofNat_mul] at left right
  rw [Nat.mul_comm s y] at h
  exact .inr ⟨by omega,by omega⟩

structure Book (G : Graph n) (S : List (Fin n)) (t D x y : Nat) (A B M : Row) : Prop
    extends Ledger G S t D x y A B M where
  routed : Routed x y M

theorem Book.combine (g : Book G S t D x y A B M) (h : Book G S' t D x y A' B' M')
    (len : S.length+S'.length=T.length) (sub : ∀u∈T,u∈S ∨ u∈S') :
    Book G T t D x y (A++A') (B++B') (M++M') :=
  ⟨g.toLedger.combine h.toLedger len sub,fun _ i =>
     (List.mem_append.mp i).elim (g.routed _) (h.routed _)⟩

/-- A strip obligation uses at most half the length.  60 pays lengths below six. -/
theorem shorten (x y : Nat) (X : List Nat) (hp : ∀s∈X,0<s) :
    ∃M, Proper M ∧ Routed x y M ∧ 2*weight M≤X.sum ∧
      ∀P,60∣P → (∀e∈M,e.2∣P) → ∀s∈X,s∣P := by
  induction X with
  | nil => exact ⟨[],by simp [Proper],by simp [Routed],by simp [weight],by simp⟩
  | cons s X ih =>
    obtain ⟨M,ok,ro,c,e⟩ := ih (fun _ i => hp _ (List.mem_cons_of_mem _ i))
    have pos := hp s List.mem_cons_self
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
      · exact .inl ⟨s,1,by dsimp;omega,by dsimp;omega,by simp⟩
      exact ro _ k
    · simp only [weight,List.map_cons,List.sum_cons] at *;omega
    intro P r m i l
    rcases List.mem_cons.mp l with rfl|l
    · exact m _ List.mem_cons_self
    exact e _ r (fun _ i => m _ (List.mem_cons_of_mem _ i)) _ l


theorem all_debt (sc : SCCBound G t) (par : ParallelAt G D x y)
    (eq : ∀z,z∈S ↔ Same G w z) :
    ∃M, Proper M ∧ Routed x y M ∧ 2*weight M≤S.length ∧
      ∀P,60∣P → (∀e∈M,e.2∣P) → ∀u∈S,∀a b,Circuit G u a b → Strip D a b x y → Weld G t P u a b := by
  obtain ⟨X,b,p,l⟩ := pick_border sc par S
  obtain ⟨M,m,ro,a,k⟩ := shorten x y X p
  refine ⟨M,m,ro,by omega,?_⟩
  intro P six z u i a b cu st
  obtain ⟨a,b,r,s,v,L,cr⟩ := cu
  exact l P (k _ six z) u _ _ L ⟨a,b,r,s,v,cr⟩
    (Round.subset eq i ⟨a,b,r,s,v,cr⟩) st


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


theorem leftover (sc : SCCBound G t) (par : ParallelAt G D x y)
    (eq : ∀z,z∈S ↔ Same G w z) (hu : u∈S) (c : Circuit G u a b) (strip : Strip D a b x y) :
    ∃M, Proper M ∧ Routed x y M ∧ a+b+2*weight M≤S.length ∧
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
  obtain ⟨M,m,ro,le,k⟩ := shorten x y X g
  refine ⟨M,m,ro,by omega,?_⟩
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


end ILR.Joint.Hinge
