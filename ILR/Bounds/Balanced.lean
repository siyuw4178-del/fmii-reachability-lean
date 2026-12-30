import ILR.Bounds.EdgeCost

namespace ILR.Joint.Free
variable {n m t P D x y i j a b c d e f g h r s K H : Nat}
  {G : Graph n} {u v w z : Fin n} {S L : List (Fin n)}
  {A B M : Row}

theorem Pack.edge_pays (pack : Pack G (List.finRange n) x y A B M)
    (sc : SCCBound G t) (hp : 0<P)
    (border : ∀ u a b, Circuit G u a b → Strip D a b x y → Weld G t P u a b)
    (mix : ∀ p∈M, p.2 ∣ P) (pair : Across A B P) :
    EdgePaid G t D P x y := by
  refine ⟨hp,border,?_⟩
  · intro u v a b c d f g _ _ z
    have left : 0<det a b x y := by
      have := z.1
      simp only [form,det,Int.neg_mul] at this ⊢;omega
    have right : 0<det x y c d := by
      have := z.2
      simp only [form,det,Int.neg_mul,Int.mul_neg,Int.mul_comm] at this ⊢;omega
    rcases pack.has u (by simp [List.finRange]) with h|⟨ha,_⟩
    · exact h.pay mix
    rcases pack.has v (by simp [List.finRange]) with h|⟨_,hb⟩
    · exact (h.pay mix).symm
    obtain ⟨w,i,j,hw,tw,pw⟩ := ha _ _ f left
    obtain ⟨z,k,l,hz,tz,pz⟩ := hb _ _ g right
    have pos := cut_increasing (tw.size sc).1 (tz.size sc).1 (pack.cut.1 _ pw) (pack.cut.2 _ pz)
    exact ⟨i,j,k,l,⟨w,.inl hw,tw⟩,⟨z,.inr hz,tz⟩,pos,
      PairMod.of_dvd (pair _ _ _ _ pw pz)⟩

def sumCost (n k K H : Nat) := H * mixCost n k * K

theorem CutEnvelope.edge_budget (h : CutEnvelope n K) (g : LandauEnvelope n H)
    (hn : 0<n) (k : Nat) (sc : SCCBound G t) : EdgeBudget G t (sumCost n k K H) := by
  constructor
  · obtain ⟨_,pos,less,_⟩ := g [] (by simp) (by simp)
    obtain ⟨_,l,le,_⟩ := h 0 0 [] [] (by simp [mass]) (by simp [Side])
    have pm : 0 < mixCost n k := Nat.mul_pos (Nat.pow_pos (Nat.mul_pos hn hn)) (period_pos _)
    exact Nat.mul_pos (Nat.mul_pos (by omega) pm) (by omega)
  intro x y par
  obtain ⟨A,B,M,pk⟩ := make_pack x y (show Closed G (List.finRange n) from
    fun _ _ _ _ => by simp [List.finRange])
  have cost := pk.cost
  rw [List.length_finRange] at cost
  obtain ⟨N,z,l,pay⟩ := charge_mix hn k (M:=M) (by omega) pk.small
  obtain ⟨P,r,s,ac⟩ := h x y A B (by omega) pk.cut
  obtain ⟨T,len,ps,bd⟩ := pick_border sc par (List.finRange n)
  rw [List.length_finRange] at len
  obtain ⟨F,pos,le,cm⟩ := g T len ps
  refine ⟨F*N*P, Nat.mul_le_mul (Nat.mul_le_mul le l) s,pk.edge_pays sc
    (Nat.mul_pos (Nat.mul_pos pos z) r) ?_ ?_ ?_⟩
  · intro u a b cu st
    obtain ⟨p,q,i,j,v,L,cr⟩ := cu
    refine bd _ ?_ u a b L ⟨p,q,i,j,v,cr⟩ (by intro w _;simp [List.finRange]) st
    intro w hw
    exact Nat.dvd_trans (cm _ hw) (Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _))
  · intro p mem
    exact Nat.dvd_trans (pay _ mem) (Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_mul_right _ _))
  · intro a b c d p q
    exact Int.dvd_trans (ac _ _ _ _ p q) (Int.ofNat_dvd.mpr (Nat.dvd_mul_left _ _))

noncomputable def balancedLimit (n t k : Nat) :=
  cap n t (sumCost n k (cutValue n) (landau n))

theorem balanced_iff (hn : 0<n) (ht : 0<t) (sc : SCCBound G t) (k : Nat)
    (U : Inputs n m) : LocallyReachable G U ↔ IsReachableIn G U (balancedLimit n t k) :=
  edge_iff sc ht ((cut_spec n).1.edge_budget (landau_spec n).1 hn k sc) U

theorem balanced (hn : 0<n) (G : Graph n) (U : Inputs n m) (k : Nat) :
    LocallyReachable G U ↔ IsReachableIn G U (balancedLimit n n k) :=
  balanced_iff hn hn (all_scc G) k U

theorem explicit_iff (hn : 0<n) (ht : 0<t) (sc : SCCBound G t) (k j : Nat)
    (U : Inputs n m) :
    LocallyReachable G U ↔ IsReachableIn G U (cap n t (sumCost n k (cutValue n) (edgeCost n j))) :=
  edge_iff sc ht ((cut_spec n).1.edge_budget (charge_edge hn j) hn k sc) U

end ILR.Joint.Free
