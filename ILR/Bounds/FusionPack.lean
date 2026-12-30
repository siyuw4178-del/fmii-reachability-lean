import ILR.Bounds.FusionPure
/-! Joint ledger on all components.  A component with a strip cycle and ANY
nonparallel cycle is charged as mixed, not necessarily one on each side. -/
namespace ILR.Joint.Fusion
open Free Reinvest
variable {a b c d i j k l m n p q r s t x y z h K Q D R L P : Nat}
  {A B C E M A' B' M' : Row} {G : Graph n} {u v w : Fin n} {S S' T : List (Fin n)}

theorem mixed (sc : SCCBound G t) (par : ParallelAt G D x y)
    (eq : ∀z,z∈S ↔ Same G w z) (hu : u∈S) (cv : Circuit G u a b)
    (hv : v∈S) (cw : Circuit G v c d) (pos : 0<det a b c d) :
    ∃A B M, Ledger G S t D x y A B M := by
  obtain ⟨M,m,l,dv⟩ := charge_all sc par eq
  have w0 := loop_size eq hu cv
  have v0 := loop_size eq hv cw
  have sm : 0<(det a b c d).toNat ∧ (det a b c d).toNat≤S.length*S.length := by
    have le := Nat.mul_le_mul (show a≤S.length by omega) (show d≤S.length by omega)
    simp only [det,← Int.ofNat_mul] at pos ⊢
    omega
  refine ⟨[],[],(S.length,(det a b c d).toNat)::M,?_,by simp [Side],?_,?_,?_⟩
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

theorem localLedger (sc : SCCBound G t) (par : ParallelAt G D x y)
    (eq : ∀z,z∈S ↔ Same G w z) :
    ∃A B M, Ledger G S t D x y A B M := by
  by_cases h : ∃u∈S,∃a b,Circuit G u a b ∧ Strip D a b x y
  · obtain ⟨u,hu,a,b,c,st⟩ := h
    by_cases z : ∃v∈S,∃i j,Circuit G v i j ∧ det a b i j≠0
    · obtain ⟨v,hv,i,j,e,ne⟩ := z
      by_cases f : 0<det a b i j
      · exact mixed sc par eq hu c hv e f
      exact mixed sc par eq hv e hu c (by rw [flip_det];omega)
    exact pure sc par eq hu c st (fun v hv i j e =>
      Classical.byContradiction fun g => z ⟨v,hv,i,j,e,g⟩)
  obtain ⟨A,B,M,p⟩ := same_pack x y eq
  exact ⟨A,B,M,by have := p.cost;omega,p.cut,p.small,p.has,
    fun _ _ u hu a b c st => (h ⟨u,hu,a,b,c,st⟩).elim⟩

theorem ledger (sc : SCCBound G t) (par : ParallelAt G D x y) (cl : Closed G S) :
    ∃A B M, Ledger G S t D x y A B M := by
  suffices ∀ k : Nat, ∀ L : List (Fin n), L.length ≤ k → Closed G L →
    ∃ A B M, Ledger G L t D x y A B M from this S.length S (Nat.le_refl _) cl
  have emp : Ledger G [] t D x y [] [] [] :=
    ⟨by simp [mass,weight],by simp [Side],by simp [Proper],by simp,by simp⟩
  intro k
  induction k with
  | zero =>
    intro L le _
    have e : L=[] := List.eq_nil_of_length_eq_zero (by omega)
    exact ⟨[],[],[],e.symm ▸ emp⟩
  | succ k ih =>
    intro L le h
    cases L with
    | nil => exact ⟨[],[],[],emp⟩
    | cons w L =>
      obtain ⟨F,R,eq,cs,sub,len,pos⟩ := split_scc h List.mem_cons_self
      obtain ⟨A,B,M,g⟩ := localLedger sc par eq
      obtain ⟨A',B',M',f⟩ := ih R (by omega) cs
      exact ⟨_,_,_,g.combine f len sub⟩

theorem Ledger.pays (pk : Ledger G (List.finRange n) t D x y A B M)
    (sc : SCCBound G t) (hp : 0<P) (g : Debt G A B M D x y P) (pair : Across A B P) :
    EdgePaid G t D P x y := by
  refine ⟨hp,fun u => pk.border P g u (by simp [List.finRange]),?_⟩
  intro u v a b c d f h _ _ z
  have left : 0<det a b x y := by
    have := z.1
    simp only [form,det,Int.neg_mul] at this ⊢;omega
  have right : 0<det x y c d := by
    have := z.2
    simp only [form,det,Int.neg_mul,Int.mul_neg,Int.mul_comm] at this ⊢;omega
  rcases pk.has u (by simp [List.finRange]) with m|⟨ha,_⟩
  · exact m.pay g.2.1
  rcases pk.has v (by simp [List.finRange]) with m|⟨_,hb⟩
  · exact (m.pay g.2.1).symm
  obtain ⟨w,i,j,hw,tw,pw⟩ := ha _ _ f left
  obtain ⟨z,k,l,hz,tz,pz⟩ := hb _ _ h right
  have pos := cut_increasing (tw.size sc).1 (tz.size sc).1 (pk.cut.1 _ pw) (pk.cut.2 _ pz)
  exact ⟨i,j,k,l,⟨w,.inl hw,tw⟩,⟨z,.inr hz,tz⟩,pos,
      PairMod.of_dvd (pair _ _ _ _ pw pz)⟩

end ILR.Joint.Fusion
