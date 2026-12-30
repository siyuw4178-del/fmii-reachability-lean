import ILR.Bounds.FareyCover
/-! Shared shift and late addressing. No coprimality between the
window widths is postulated. Their single common multiple suffices. -/
namespace ILR.Joint.Previsit.Reset
open Free Spectrum
variable {a b c d i j k l n m x y r s t p q z h f g B Y K U V X : Nat}

open Bridge (lcmList list_spec list_pos)
variable {Z W E : Int} {P : List Nat} {L : Nat} {width : Nat → Nat} {D : Nat → Int}

theorem stripInt (pr : Prime p) (g : ¬(p:Int)∣E) (d : (p:Int)∣E*Z) :
    (p:Int)∣Z := by
  rw [←Int.natAbs_dvd_natAbs,Int.natAbs_mul,Int.natAbs_ofNat] at d
  rw [←Int.natAbs_dvd_natAbs,Int.natAbs_ofNat] at g ⊢
  exact strip pr g d

theorem same_block (sz : m∣L) (div : (L:Int) ∣ Z-W)
    (n : Slit p m Z) (q : Slit p m W) : (p:Int)∣Z-W := by
  obtain ⟨a,al,u⟩ := n
  obtain ⟨b,bl,v⟩ := q
  have h := Int.dvd_sub u v
  rw [show Z-a-(W-b) = Z-W-((a:Int)-b) by omega] at h
  have u := Int.dvd_trans (Int.ofNat_dvd.mpr (Nat.dvd_mul_left m p)) h
  have g := Int.dvd_sub (Int.dvd_trans (Int.ofNat_dvd.mpr sz) div) u
  rw [show Z-W-(Z-W-((a:Int)-b))=(a:Int)-b by omega] at g
  have e := zero_small g (by omega) (by omega)
  rw [e,Int.sub_zero] at h
  exact Int.dvd_trans (Int.ofNat_dvd.mpr (Nat.dvd_mul_right p m)) h

def Compatible (P : List Nat) (width : Nat → Nat) (D : Nat → Int) (Z : Int) :=
  ∀ p∈P, Slit p (width p) (D p*Z)

theorem align (spec : ∀ p∈P, width p∣L ∧ Prime p ∧ ¬(p:Int)∣D p)
    (a : Compatible P width D Z) (b : Compatible P width D W)
    (div : (L:Int)∣Z-W) : (↑(lcmList P):Int)∣Z-W := by
  rw [←Int.natAbs_dvd_natAbs,Int.natAbs_ofNat,list_spec]
  intro p hp
  obtain ⟨sz,pr,g⟩ := spec p hp
  have v : (L:Int)∣D p*Z-D p*W := by
    rw [←Int.mul_sub]
    exact Int.dvd_trans div (Int.dvd_mul_left _ _)
  have r := same_block sz v (a p hp) (b p hp)
  rw [←Int.mul_sub] at r
  simpa only [Int.natAbs_ofNat] using Int.natAbs_dvd_natAbs.mpr (stripInt pr g r)

theorem squeeze {code : Nat → Nat} (lt : n<k)
    (bound : ∀ i<k, code i<n) (inj : ∀ i<k, ∀ j<k, i<j → code i=code j → False) : False := by
  have nd : ((List.range k).map code).Nodup := by
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
    intro i j l r
    exact inj i (List.mem_range.mp l) j (List.mem_range.mp r)
  have sub : (List.range k).map code⊆List.range n := by
    intro x h
    obtain ⟨i,l,rfl⟩ := List.mem_map.mp h
    exact List.mem_range.mpr (bound i (List.mem_range.mp l))
  have := len_sub nd sub
  rw [List.length_map,List.length_range,List.length_range] at this; omega

theorem shift (pl : 0<L) (spec : ∀ p∈P, width p∣L ∧ Prime p ∧ ¬(p:Int)∣D p)
    (count : n*L<lcmList P) :
    ∃ T<lcmList P, ∀ t : Nat, 0<t → t≤n → ¬Compatible P width D ((t:Int)-T) := by
  classical
  apply Classical.byContradiction
  intro fail
  have ch (T : Nat) : ∃ t, T<lcmList P →
      0<t ∧ t≤n ∧ Compatible P width D ((t:Int)-T) := by
    by_cases h : T<lcmList P
    · apply Classical.byContradiction
      intro e
      exact fail ⟨T,h,fun k i j z => e ⟨k,fun _ => ⟨i,j,z⟩⟩⟩
    exact ⟨0,fun x => False.elim (h x)⟩
  let f := fun T => Classical.choose (ch T)
  have fs (T : Nat) (h : T<lcmList P) :
      0<f T ∧ f T≤n ∧ Compatible P width D ((f T:Int)-T) :=
    Classical.choose_spec (ch T) h
  let code := fun T => T%L+L*(f T-1)
  have decode (T : Nat) : code T/L=f T-1 ∧ code T%L=T%L := by
    dsimp only [code]
    rw [Nat.add_mul_div_left _ _ pl,Nat.div_eq_of_lt (Nat.mod_lt _ pl),Nat.zero_add,
      Nat.add_mul_mod_self_left,Nat.mod_mod]
    exact ⟨rfl,rfl⟩
  apply squeeze (code:=code) count
  · intro i h
    have e := fs i h
    exact (Nat.div_lt_iff_lt_mul pl).mp (by rw [(decode i).1];omega)
  intro i hi j hj lt same
  obtain ⟨p1,_,u⟩ := fs i hi
  obtain ⟨p2,_,v⟩ := fs j hj
  have eq := decode i
  have q := decode j
  rw [same] at eq
  have ff : f i=f j := by omega
  have mod : i%L=j%L := by omega
  rw [ff] at u
  have e : (L:Int)∣(j:Int)-i := by
    rw [Int.dvd_iff_emod_eq_zero,←Int.emod_eq_emod_iff_emod_sub_eq_zero];omega
  have g := align spec u v (by rwa [show (f j:Int)-i-(f j-j)=(j:Int)-i by omega])
  have z := zero_small g (by omega) (by omega)
  omega

theorem choose_shift (pl : 0<L) (spec : ∀ p∈P, width p∣L ∧ Prime p ∧ ¬(p:Int)∣D p) :
    ∃ T<lcmList P, ∀ t : Nat, 0<t → Compatible P width D ((t:Int)-T) → lcmList P≤t*L := by
  have s : 0<lcmList P := list_pos _ (fun p h => Nat.lt_trans (by decide) (spec p h).2.1.1)
  have u := Nat.div_mul_le_self (lcmList P-1) L
  obtain ⟨T,ht,g⟩ := shift pl spec (show (lcmList P-1)/L*L<lcmList P by omega)
  refine ⟨T,ht,?_⟩
  intro t pt h
  exact Nat.le_of_not_lt (fun e => g t pt ((Nat.le_div_iff_mul_le pl).mpr (by omega)) h)

theorem product_mod (pr : Prime p) (np : ¬p∣m) (g : (m:Int)∣Z)
    (v : (p:Int)∣Z) : (↑(p*m):Int)∣Z := by
  obtain ⟨x,rfl⟩ := g
  have h := stripInt pr (show ¬(p:Int)∣(m:Int) by exact fun e => np (Int.ofNat_dvd.mp e)) v
  obtain ⟨u,rfl⟩ := h
  exact ⟨u,by rw [Int.ofNat_mul,Int.mul_comm (p:Int) m,Int.mul_assoc]⟩

/-- At arbitrarily late laps synchronize the windows of every active label.
A zero coefficient D p switches off the condition for label p. -/
theorem address (good : Independent P) (pl : 0<L)
    (ready : ∀ p∈P, D p=0 ∨ Prime p ∧ 0<D p ∧ ¬(p:Int)∣D p ∧
      ¬p∣L ∧ 0<width p ∧ width p∣L)
    (H : Nat → Int) (T : Nat) :
    ∃ h≥T, L∣h ∧ ∀ p∈P, D p≠0 → Slit p (width p) (D p*(h:Int)+H p) := by
  let A := fun p => D p*(L:Int)
  let r := fun p => (H p%width p).toNat
  have choose (p : Nat) (hp : p∈P) : A p=0 ∨ Prime p ∧ 0<A p ∧ ¬(p:Int)∣A p := by
    rcases ready p hp with e|⟨pr,pos,g,ok,_⟩
    · exact .inl (by rw [show A p=D p*L by rfl,e,Int.zero_mul])
    exact .inr ⟨pr,Int.mul_pos pos (by omega),fun h => ok (Int.ofNat_dvd.mp (stripInt pr g h))⟩
  obtain ⟨z,l,_,v⟩ := Independent.mix (P:=P) (Q:=[]) good (fun _ => 0) A
    (fun p => H p - (r p:Int)) choose T
  refine ⟨L*z,Nat.le_trans l (Nat.le_mul_of_pos_left z pl),Nat.dvd_mul_right _ _,?_⟩
  intro p hp ne
  obtain ⟨pr,pos,g,ok,pw,w⟩ := (ready p hp).resolve_left ne
  have rs : r p<width p := by
    have u := Int.emod_lt (H p) (b:=(width p:Int)) (by omega)
    rw [Int.natAbs_ofNat] at u;unfold r;omega
  have rd : (width p:Int)∣H p-r p := by
    rw [show (r p:Int)=H p%width p from Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),
        Int.dvd_iff_emod_eq_zero,←Int.emod_eq_emod_iff_emod_sub_eq_zero,Int.emod_emod]
  refine ⟨r p,rs,product_mod pr (fun d => ok (Nat.dvd_trans d w)) ?_ ?_⟩
  · rw [Int.add_sub_assoc]
    exact Int.dvd_add (Int.dvd_trans (Int.ofNat_dvd.mpr (Nat.dvd_trans w (Nat.dvd_mul_right L z)))
      (Int.dvd_mul_left _ _)) rd
  have q := v p hp (Int.ne_of_gt (Int.mul_pos pos (show (0:Int)<L by omega)))
  rwa [Int.ofNat_mul,←Int.mul_assoc,Int.add_sub_assoc]

end ILR.Joint.Previsit.Reset
