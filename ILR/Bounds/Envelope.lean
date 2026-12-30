import ILR.Bounds.Packs

namespace ILR.Joint.Free
variable {n t P D x y i j a b c d e f g h r s K : Nat}
  {G : Graph n} {u v w z : Fin n} {S L : List (Fin n)}
  {A B M : Row}

/-- Mixed components pay a common small lcm times at most n/(k+1)
    determinants, each of size at most n². -/
theorem mix_blocks (k : Nat) (l : weight M ≤ n)
    (small : ∀ p∈M, 0<p.2 ∧ p.2≤p.1*p.1) :
    ∃ N j : Nat, 0<N ∧ j*(k+1) ≤ weight M ∧ N≤(n*n)^j ∧
       ∀ p∈M, p.2 ∣ N*period (k*k) := by
  induction M with
  | nil => exact ⟨1,0,by decide,by simp,by simp,by simp⟩
  | cons p M ih =>
    have len : weight (p::M)=p.1+weight M := by simp [weight]
    obtain ⟨N,j,h,tot,sz,pay⟩ := ih (by omega) (fun a b => small a (List.mem_cons_of_mem _ b))
    obtain ⟨g,hg⟩ := small p List.mem_cons_self
    by_cases s : p.1≤k
    · refine ⟨N,j,h,by omega,sz,?_⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact Nat.dvd_trans (period_dvd g (Nat.le_trans hg (Nat.mul_le_mul s s)))
          (Nat.dvd_mul_left _ _)
      exact pay _ hq
    · refine ⟨N*p.2,j+1,Nat.mul_pos h g,?_,?_,?_⟩
      · rw [Nat.succ_mul]; omega
      · rw [Nat.pow_succ]
        have le : p.1≤n := by omega
        exact Nat.mul_le_mul sz (Nat.le_trans hg (Nat.mul_le_mul le le))
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_mul_right _ _)
        rw [Nat.mul_right_comm]
        exact Nat.dvd_trans (pay _ hq) (Nat.dvd_mul_right _ _)

def mixCost (n k : Nat) := (n*n)^(n/(k+1))*period (k*k)

theorem charge_mix (hn : 0<n) (k : Nat) (l : weight M ≤ n)
    (small : ∀ p∈M, 0<p.2 ∧ p.2≤p.1*p.1) :
    ∃ N : Nat, 0<N ∧ N≤mixCost n k ∧ ∀ p∈M, p.2 ∣ N := by
  obtain ⟨N,j,h,tot,sz,pay⟩ := mix_blocks k l small
  have exp := (Nat.le_div_iff_mul_le (show 0<k+1 by omega)).mpr (Nat.le_trans tot l)
  have cost := Nat.le_trans sz (Nat.pow_le_pow_right (Nat.mul_pos hn hn) exp)
  exact ⟨_,Nat.mul_pos h (period_pos _),Nat.mul_le_mul_right _ cost,pay⟩

def Across (A B : Row) (P : Nat) :=
  ∀ a b c d, (a,b)∈A → (c,d)∈B → det a b c d ∣ (P:Int)

/-- Pure arithmetic extremum, with no graph or SCC left in the condition. -/
def CutEnvelope (n K : Nat) :=
  ∀ x y A B, mass A+mass B ≤ n → Side x y A B → ∃ P, 0<P ∧ P≤K ∧ Across A B P

theorem Mixed.pay (h : Mixed G u M) (pay : ∀ p∈M, p.2 ∣ P) :
    Assist G P u v := by
  obtain ⟨w,z,a,b,c,d,k,h,g,f,e,pos,mem⟩ := h
  have dv := Int.ofNat_dvd.mpr (pay _ mem)
  simp only [Int.toNat_of_nonneg (Int.le_of_lt pos)] at dv
  exact ⟨a,b,c,d,⟨w,.inl h,f⟩,⟨z,.inl g,e⟩,pos,PairMod.of_dvd dv⟩

theorem Assist.symm (h : Assist G P u v) : Assist G P v u := by
  obtain ⟨a,b,c,d,⟨w,h,f⟩,⟨z,g,e⟩,p,q⟩ := h
  exact ⟨a,b,c,d,⟨w,h.symm,f⟩,⟨z,g.symm,e⟩,p,q⟩

theorem Pack.pays (pack : Pack G (List.finRange n) x y A B M)
    (sc : SCCBound G t) (hp : 0<P) (border : period t ∣ P)
    (mix : ∀ p∈M, p.2 ∣ P) (pair : Across A B P) :
    Paid G D P x y := by
  refine ⟨hp,?_,?_⟩
  · intro u a b cyc _
    obtain ⟨p,l⟩ := cyc.size sc
    apply Nat.dvd_trans _ border
    by_cases z : 0<a
    · exact Nat.dvd_trans (Nat.gcd_dvd_left _ _) (period_dvd z (by omega))
    · exact Nat.dvd_trans (Nat.gcd_dvd_right _ _) (period_dvd (by omega) (by omega))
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

def total (n t k K : Nat) := period t * mixCost n k * K

theorem CutEnvelope.budget (h : CutEnvelope n K) (hn : 0<n) (k : Nat)
    (sc : SCCBound G t) : Budget G t (total n t k K) := by
  intro x y
  obtain ⟨A,B,M,pk⟩ := make_pack x y (show Closed G (List.finRange n) from
    fun _ _ _ _ => by simp [List.finRange])
  have cost := pk.cost
  rw [List.length_finRange] at cost
  obtain ⟨N,z,l,pay⟩ := charge_mix hn k (M:=M) (by omega) pk.small
  obtain ⟨P,r,s,ac⟩ := h x y A B (by omega) pk.cut
  refine ⟨period t * N * P, Nat.mul_le_mul (Nat.mul_le_mul_left _ l) s,pk.pays sc
    (Nat.mul_pos (Nat.mul_pos (period_pos _) z) r) ?_ ?_ ?_⟩
  · exact Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _)
  · intro p mem
    exact Nat.dvd_trans (pay _ mem) (Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_mul_right _ _))
  · intro a b c d p q
    exact Int.dvd_trans (ac _ _ _ _ p q) (Int.ofNat_dvd.mpr (Nat.dvd_mul_left _ _))

end ILR.Joint.Free
