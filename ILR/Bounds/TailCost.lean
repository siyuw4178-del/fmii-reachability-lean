import ILR.Bounds.TailBill
namespace ILR.Joint.Tail.Thin
open Free
open Bridge (lcmList list_spec list_pos Fee Tiny absolute present square cube cubeRoot cube_spec
  heavy_light big_cost reduce_row absolute_bound overhead_power row_payment count_large largeRow)
open Direct (heavyFee toll wages costH bits mulbits)
open Direct.Thin (dirt gateCount free_up borders line exposure)
open Kink.Thin (normal_length unit normal x_pos y_pos axis)
variable {a b c d i j k l n m x y r s t p q z u v h K P Y F D : Nat} {A B C E : Row}


def Active (A B : Row) (x y Y F p : Nat) :=
  ∃ a b c d, (a,b)∈A ∧ (c,d)∈B ∧ Tag Y F a b c d x y p

theorem one (side : Side x y A B) (hY : 128≤Y) (left : Leaning A)
    (ha : (a,b)∈A) (hb : (c,d)∈B) (cp : 0<c) (bp : 0<b) (prim : c.gcd d=1)
    (pay : ∀ p∈allDets A B, Active A B x y Y F p → p∣P)
    (tax : Covers Y F d c ∧ Charges A Y F c d) :
    (det a b c d).natAbs∣P*F := by
  have pos : 0<det a b c d := cut_increasing (strict_length (side.1 _ ha)).1
    (strict_length (side.2 _ hb)).2 (side.1 _ ha) (side.2 _ hb)
  by_cases low : (det a b c d).natAbs≤Y
  · exact Nat.dvd_trans (tax.1 _ (by omega) (.inl low)) (Nat.dvd_mul_left _ _)
  by_cases bad : Bad Y (a+b) (d+c)
  · exact Nat.dvd_trans (tax.2.2 _ _ ha bad) (Nat.dvd_mul_left _ _)
  apply Nat.dvd_trans _ (Nat.dvd_mul_right P F)
  apply pay
  · exact List.mem_flatMap.mpr ⟨(a,b),ha,List.mem_map.mpr ⟨(c,d),hb,by dsimp;omega⟩⟩
  exact ⟨a,b,c,d,ha,hb,effective hY (by omega) (side.1 _ ha) (side.2 _ hb) cp bp
    (left _ _ ha) prim (by omega) bad tax.1⟩

theorem all_pay (side : Side x y A B) (hY : 128≤Y) (sl : Leaning A)
    (ha : (a,b)∈A) (hb : (c,d)∈B)
    (pay : ∀ p∈allDets A (B.map clean), Active A (B.map clean) x y Y F p → p∣P)
    (tax : ∀ c d, (c,d)∈B.map clean → Covers Y F d c ∧ Charges A Y F c d)
    (left : a∣u) (right : d∣v) :
    (det a b c d).natAbs∣P*F*(u*v) := by
  by_cases z : b=0 ∨ c=0
  · have z' : (b:Int)*c=0 := by rcases z with rfl|rfl <;> simp
    rw [det,z',Int.sub_zero,Int.natAbs_mul,Int.natAbs_ofNat,Int.natAbs_ofNat]
    exact Nat.dvd_trans (Nat.mul_dvd_mul left right) (Nat.dvd_mul_left _ _)
  have f := cleaner (c:=c) (y_pos (c:=c) (d:=d) (side.2 _ hb))
  have h : ((clean (c,d)).1,(clean (c,d)).2)∈B.map clean := List.mem_map.mpr ⟨_,hb,rfl⟩
  have cp : 0<(clean (c,d)).1 := by
    change 0<c/(d.gcd c)
    have g := Nat.div_mul_cancel (Nat.gcd_dvd_right d c)
    apply Nat.pos_of_ne_zero
    intro q
    rw [q,Nat.zero_mul] at g
    exact z (.inr g.symm)
  have g := one (clean_side side) hY sl ha h cp (by omega) f.1 pay (tax _ _ h)
  rw [f.2 a b,Int.natAbs_mul,Int.natAbs_ofNat]
  exact Nat.mul_dvd_mul g (Nat.dvd_trans (Nat.gcd_dvd_left _ _)
    (Nat.dvd_trans right (Nat.dvd_mul_left _ _)))

def partialFee (n j Y K : Nat) :=
  (heavyFee n 0 j*K*taxLimit n Y j)*taxLimit n Y j*(heavyFee n 0 j * heavyFee n 0 j)

theorem enough_one (pos : 0<K) (n j Y : Nat) : 1≤partialFee n j Y K := by
  change 0<_
  unfold partialFee taxLimit heavyFee
  repeat first | apply Nat.mul_pos | apply Nat.pow_pos | exact pos | exact Nat.succ_pos _

theorem fit (top : Cap n K) (pos : 0<K) (hY : 128≤Y) (ys : Y≤n)
    (scale : n*n≤Y*(Y*Y)) (side : Side x y A B) (sl : Leaning A)
    (space : A≠[] → B≠[] → mass A+mass B+(x+y)+dirt k≤n)
    (cover : n*(n*n)≤period k) (hj : n<cube (j+1)) :
    Fee absolute A B (partialFee n j Y K) := by
  classical
  by_cases empty : A=[] ∨ B=[]
  · refine ⟨1,by decide,enough_one pos _ _ _,?_⟩
    rcases empty with rfl|rfl <;> simp
  have an : A≠[] := fun h => empty (.inl h)
  have bn : B≠[] := fun h => empty (.inr h)
  obtain ⟨a,b,ha⟩ := present an
  obtain ⟨c,d,hb⟩ := present bn
  have pr : 0<x := x_pos (side.2 _ hb)
  have ps : 0<y := y_pos (side.1 _ ha)
  have room := space an bn
  have rays := clean_side side
  have tt := clean_mass B
  have hn : 0<n := by omega
  have mass' : mass A+mass (B.map clean)≤n := by omega
  have z' := Nat.mul_le_mul mass' mass'
  have cover' : n*n ≤ period k := Nat.le_trans (Nat.le_mul_of_pos_left _ hn) cover
  obtain ⟨T,t0,tb,tax⟩ := fixed_bill rays mass' hY ys scale hj
  let L := (allDets A (B.map clean)).filter (fun p => decide (Active A (B.map clean) x y Y T p))
  let F : Rig := ⟨A,B.map clean,x,y,pr,ps,rays,⟨_,_,ha⟩,L,Y,T,t0,
    fun _ h => of_decide_eq_true (List.mem_filter.mp h).2,k,Nat.le_trans z' cover'⟩
  have p := top F (Nat.le_trans (Nat.mul_le_mul (by omega : x≤n) z') cover)
    (by change mass A+mass (B.map clean)+(x+y)+dirt k≤n;omega)
  have toll := toll_bound F (show mass A+mass (B.map clean)+(x+y)≤n by omega) hn hj
  obtain ⟨G,g0,gg,gp⟩ := axis (A:=A) Prod.fst (by omega : mass A≤n)
    (fun _ e => ⟨x_pos (side.1 _ e),Nat.le_add_right _ _⟩) hn hj
  obtain ⟨H,h0,hh,hp⟩ := axis (A:=B) Prod.snd (by omega : mass B≤n)
    (fun _ e => ⟨y_pos (side.2 _ e),Nat.le_add_left _ _⟩) hn hj
  refine ⟨F.P*T*(G*H), Nat.mul_pos (Nat.mul_pos F.Ppos t0) (Nat.mul_pos g0 h0),
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_trans p
      (Nat.mul_le_mul (Nat.mul_le_mul_right K toll) tb)) tb) (Nat.mul_le_mul gg hh),?_⟩
  rintro ⟨a,b⟩ f ⟨c,d⟩ g
  apply all_pay side hY sl f g _ tax (gp _ f) (hp _ g)
  intro t ht act
  exact (list_spec _ F.P).mp (Nat.dvd_refl F.P) _ (List.mem_filter.mpr ⟨ht,decide_eq_true act⟩)

end ILR.Joint.Tail.Thin
