import ILR.Bounds.KinkNormal

namespace ILR.Joint.Kink.Thin
open Free
open Bridge (lcmList list_spec list_pos Fee Tiny absolute present square cube cubeRoot cube_spec
  heavy_light big_cost reduce_row absolute_bound overhead_power row_payment count_large largeRow)
open Direct (heavyFee toll wages costH bits mulbits)
open Direct.Thin (dirt gateCount free_up borders line exposure)
variable {a b c d i j k l n m x y r s t p q z u v h K P : Nat} {A B C E : Row}

def Active (A B : Row) (x y p : Nat) :=
  ∃ a b c d, (a,b)∈A ∧ (c,d)∈B ∧ Tag a b c d x y p

theorem individual (side : Side x y A B) (ha : (a,b)∈A) (hb : (c,d)∈B) (hc : 0<c)
    (prim : a.gcd b=1)
    (pay : ∀ p∈allDets A B, Active A B x y p → p∣P)
    (strip : (det a b c d).natAbs≤4*(d+c) → (det a b c d).natAbs∣K) :
    (det a b c d).natAbs∣P*K := by
  have pos : 0<det a b c d := cut_increasing (strict_length (side.1 _ ha)).1
    (strict_length (side.2 _ hb)).2 (side.1 _ ha) (side.2 _ hb)
  by_cases e : (det a b c d).natAbs≤4*(d+c)
  · exact Nat.dvd_trans (strip e) (Nat.dvd_mul_left _ _)
  apply Nat.dvd_trans _ (Nat.dvd_mul_right P K)
  apply pay
  · exact List.mem_flatMap.mpr ⟨(a,b),ha,List.mem_map.mpr ⟨(c,d),hb,by dsimp;omega⟩⟩
  exact ⟨a,b,c,d,ha,hb,side.1 _ ha,side.2 _ hb,prim,hc,
    y_pos (c:=c) (d:=d) (side.2 _ hb),by omega,by omega⟩

theorem all_pay (side : Side x y A B) (ha : (a,b)∈A) (hb : (c,d)∈B)
    (bill : ∀ p∈allDets (A.map unit) B, Active (A.map unit) B x y p → p∣P)
    (strip : ∀ a b c d, (a,b)∈A.map unit → (c,d)∈B →
      (det a b c d).natAbs≤4*(d+c) → (det a b c d).natAbs∣K)
    (left : a∣u) (right : d∣v) :
    (det a b c d).natAbs∣P*K*(u*v) := by
  by_cases z : c=0
  · subst c
    rw [det,Int.natCast_zero,Int.mul_zero,Int.sub_zero,Int.natAbs_mul,
      Int.natAbs_ofNat,Int.natAbs_ofNat]
    exact Nat.dvd_trans (Nat.mul_dvd_mul left right) (Nat.dvd_mul_left _ _)
  have f := normal (b:=b) (x_pos (a:=a) (b:=b) (side.1 _ ha))
  have h : ((unit (a,b)).1,(unit (a,b)).2)∈A.map unit := List.mem_map.mpr ⟨_,ha,rfl⟩
  have g := individual (normal_side side) h hb (by omega) f.1 bill
    (strip _ _ _ _ h hb)
  rw [f.2.2 c d,Int.natAbs_mul,Int.natAbs_ofNat]
  exact Nat.mul_dvd_mul g (Nat.dvd_trans (Nat.gcd_dvd_left _ _)
    (Nat.dvd_trans left (Nat.dvd_mul_right _ _)))

def partialFee (n j z h K : Nat) :=
  (heavyFee n 0 j*K*840)*stripFee n z h*(heavyFee n 0 j * heavyFee n 0 j)

theorem enough_one (pos : 0<K) (n j z h : Nat) : 1≤partialFee n j z h K := by
  change 0<_
  unfold partialFee heavyFee stripFee
  repeat first | apply Nat.mul_pos | apply Nat.pow_pos | exact pos | exact Nat.succ_pos _

theorem fit (top : Cap n K) (pos : 0<K) (hz : 0<z) (hn : 0<n) (side : Side x y A B)
    (space : A≠[] → B≠[] → mass A+mass B+(x+y)+dirt k≤n)
    (cover : n*(n*n)≤period k) (hj : n<cube (j+1)) (h0 : n≤(h+1)*(h+1)) :
    Fee absolute A B (partialFee n j z h K) := by
  classical
  by_cases empty : A=[] ∨ B=[]
  · refine ⟨1,by decide,enough_one pos _ _ _ _,?_⟩
    rcases empty with rfl|rfl <;> simp
  have an : A≠[] := fun h => empty (.inl h)
  have bn : B≠[] := fun h => empty (.inr h)
  obtain ⟨a,b,ha⟩ := present an
  obtain ⟨c,d,hb⟩ := present bn
  have pr : 0<x := x_pos (side.2 _ hb)
  have ps : 0<y := y_pos (side.1 _ ha)
  have room := space an bn
  have rays := normal_side side
  have tt := normal_length A
  have mass' : mass (A.map unit)+mass B≤n := by omega
  have z' := Nat.mul_le_mul mass' mass'
  have cover' : n*n ≤ period k := Nat.le_trans (Nat.le_mul_of_pos_left _ hn) cover
  let L := (allDets (A.map unit) B).filter (fun p => decide (Active (A.map unit) B x y p))
  let F : Rig := ⟨A.map unit,B,x,y,pr,ps,rays,⟨(unit (a,b)).1,(unit (a,b)).2,
      List.mem_map.mpr ⟨_,ha,rfl⟩⟩,L,
    fun _ h => of_decide_eq_true (List.mem_filter.mp h).2,k,Nat.le_trans z' cover'⟩
  have p := top F (Nat.le_trans (Nat.mul_le_mul (by omega : x≤n) z') cover)
    (by change mass (A.map unit)+mass B+(x+y)+dirt k≤n;omega)
  have toll := toll_bound F (show mass (A.map unit)+mass B+(x+y)≤n by omega) hn hj
  obtain ⟨D,d0,dd,dp⟩ := pay_strip rays mass' hn h0 hz
  obtain ⟨G,g0,gg,gp⟩ := axis (A:=A) Prod.fst (by omega : mass A≤n)
    (fun _ e => ⟨x_pos (side.1 _ e),Nat.le_add_right _ _⟩) hn hj
  obtain ⟨H,h0,hh,hp⟩ := axis (A:=B) Prod.snd (by omega : mass B≤n)
    (fun _ e => ⟨y_pos (side.2 _ e),Nat.le_add_left _ _⟩) hn hj
  refine ⟨F.P*D*(G*H), Nat.mul_pos (Nat.mul_pos F.Ppos d0) (Nat.mul_pos g0 h0),
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_trans p
      (Nat.mul_le_mul_right 840 (Nat.mul_le_mul_right K toll))) dd) (Nat.mul_le_mul gg hh),?_⟩
  rintro ⟨a,b⟩ f ⟨c,d⟩ g
  apply all_pay side f g _ dp (gp _ f) (hp _ g)
  intro t ht act
  exact (list_spec _ F.P).mp (Nat.dvd_refl F.P) _ (List.mem_filter.mpr ⟨ht,decide_eq_true act⟩)

end ILR.Joint.Kink.Thin
