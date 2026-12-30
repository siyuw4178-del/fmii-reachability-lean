import ILR.Bounds.OrbitGraph

namespace ILR.Joint.Direct
open Free
open Bridge (lcmList list_spec list_pos Fee Tiny absolute present square cube cubeRoot cube_spec
  heavy_light big_cost reduce_row absolute_bound overhead_power)
open Spectrum (Prime)
variable {a b c d i j k l n m x y r s t p q z Y K H0 : Nat} {A B C D' E : Row}
  {f : Nat × Nat → Nat × Nat → Nat}

def Tops (n K : Nat) : Prop := ∀ F : Rig, F.W+(F.k*F.k+3)*F.M≤n → F.P≤K

def reserve (k b : Nat) := (k*k+3)*(2*b)
def smallFee (n b j K : Nat) := K*(n+1)^(4*square j)*period b^3

theorem short_axis (ta : Tiny A z) (tb : Tiny B z)
    (side : Side x y A B) (fst : (a,b)∈A) (snd : (c,d)∈B) :
    ∃ r s, 0<r ∧ 0<s ∧ r+s≤mass A+mass B ∧ r+s≤2*z ∧ Side r s A B := by
  obtain ⟨r,s,u,v,dir,sz,e⟩ := Trim.short_dir (p:=mass A+3*z) (q:=mass B+3*z)
    (n:=mass A+mass B+6*z) side fst snd (by intro i a;have := ta _ a;omega)
    (by intro i a;have := tb _ a;omega) (by omega)
  exact ⟨r,s,u,v,dir,by omega,e⟩

theorem wages (side : Side x y A B) (sz : mass A ≤ n) (dir : x+y≤n) (hn : 0<n)
    (hj : n<cube (j+1)) :
    ∃ M, 0<M ∧ M≤(n+1)^(4*square j) ∧
    ∀ a b, (a,b)∈A → (det a b x y).natAbs∣M := by
  obtain ⟨C,ac,ca,v⟩ := reduce_row j sz
  obtain ⟨M,mp,b,g⟩ := Bridge.row_payment (n:=n) C (fun t => (det t.1 t.2 x y).natAbs) (by
    rintro ⟨a,b⟩ h
    have q : 0<det a b x y := side.1 _ (ca h)
    have l := bound (Nat.le_trans (mass_ge (ca h)) sz) dir
    dsimp only
    omega)
  exact ⟨M,mp,Nat.le_trans b (Nat.le_trans (Nat.pow_le_pow_right (Nat.mul_pos hn hn) v)
    (overhead_power (Nat.le_refl _) hj)),fun a b h => g _ (ac h)⟩

def Active (A B : Row) (x y p : Nat) :=
  ∃ a b c d, (a,b)∈A ∧ (c,d)∈B ∧ Tag a b c d x y p

/-- Every large prime not killed by the cut direction is a usable tag.
    Any prime lost to the direction is paid for once by the left row. -/
theorem charges (side : Side x y A B) (tb : Tiny B z)
    (row : ∀ a b, (a,b)∈A → (det a b x y).natAbs∣m)
    (tags : ∀ p, p∈Spectrum.hits z (z*z) (allDets A B) → Active A B x y p → p∣K) :
    Spectrum.volume (Spectrum.hits z (z*z) (allDets A B)) ∣ K*m := by
  apply Spectrum.all_divide (Spectrum.filtered _ List.nodup_range)
    (fun _ e => (Spectrum.valid_hit e).1.2.1)
  intro p h
  obtain ⟨hz,pr,t,l,_,e⟩ := (Spectrum.valid_hit h).1
  obtain ⟨⟨a,b⟩,ha,f⟩ := List.mem_flatMap.mp l
  obtain ⟨⟨c,d⟩,hb,rfl⟩ := List.mem_map.mp f
  have pos : 0<det a b c d := cut_increasing (strict_length (side.1 _ ha)).1
    (strict_length (side.2 _ hb)).2 (side.1 _ ha) (side.2 _ hb)
  by_cases lost : (p:Int) ∣ det a b x y
  · have j : p∣(det a b x y).natAbs := Int.natAbs_dvd_natAbs.mpr lost
    exact Nat.dvd_trans (Nat.dvd_trans j (row _ _ ha)) (Nat.dvd_mul_left _ _)
  have := tb _ hb
  dsimp at this
  refine Nat.dvd_trans (tags p h ⟨a,b,c,d,ha,hb,side.1 _ ha, side.2 _ hb, pr,by omega,?_,lost⟩)
    (Nat.dvd_mul_right _ _)
  have g := Int.ofNat_dvd.mpr e
  dsimp only at g
  rwa [Int.toNat_of_nonneg (Int.le_of_lt pos)] at g

theorem individual (ta : Tiny A z) (tb : Tiny B z)
    (side : Side x y A B) (hz : 0<z) (ha : (a,b)∈A) (hb : (c,d)∈B) :
    (det a b c d).natAbs ∣ Spectrum.volume (Spectrum.hits z (z*z) (allDets A B))*period z^3 := by
  have pos : 0<det a b c d := cut_increasing (strict_length (side.1 _ ha)).1
    (strict_length (side.2 _ hb)).2 (side.1 _ ha) (side.2 _ hb)
  have l := bound (a:=a) (b:=b) (c:=c) (d:=d) (ta _ ha) (tb _ hb)
  apply Spectrum.small_cover hz (by omega) (det_positive side) _ (by omega)
  apply List.mem_flatMap.mpr
  refine ⟨(a,b),ha,List.mem_map.mpr ⟨(c,d),hb,?_⟩⟩
  dsimp
  omega


/-- Arrays that fit after reserving the direct-clock overhead. -/
theorem fit (top : Tops n K) (pos : 0<K) (hz : 0<z) (hn : 0<n)
    (ta : Tiny A z) (tb : Tiny B z) (side : Side x y A B)
    (space : mass A+mass B+reserve k z≤n)
    (cover : n*n≤period k) (hj : n<cube (j+1)) :
    Fee absolute A B (smallFee n z j K) := by
  classical
  by_cases empty : A=[] ∨ B=[]
  · refine ⟨1,by decide,Nat.mul_pos (Nat.mul_pos pos (Nat.pow_pos (Nat.succ_pos _)))
      (Nat.pow_pos (period_pos _)),?_⟩
    rcases empty with rfl|rfl <;> simp
  obtain ⟨a,b,ha⟩ := present (show A≠[] from fun h => empty (.inl h))
  obtain ⟨c,d,hb⟩ := present (show B≠[] from fun h => empty (.inr h))
  obtain ⟨r,s,pr,ps,dir,sz,rays⟩ := short_axis ta tb side ha hb
  have mass' : mass A+mass B≤n := by omega
  let L := (Spectrum.hits z (z*z) (allDets A B)).filter (fun p => decide (Active A B r s p))
  let F : Rig := ⟨A,B,r,s,pr,ps,rays,⟨_,_,ha⟩,L,
    fun _ h => of_decide_eq_true (List.mem_filter.mp h).2,k,
    Nat.le_trans (Nat.mul_le_mul mass' mass') cover⟩
  have p := top F (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ sz) _) space)
  obtain ⟨M,mp,bnd,pay⟩ := wages rays (by omega) (by omega) hn hj
  have e := charges rays tb pay (K:=F.P) (fun p h act => (list_spec _ F.P).mp
    (Nat.dvd_refl F.P) _ (List.mem_filter.mpr ⟨h,decide_eq_true act⟩))
  refine ⟨F.P*M*period z^3,
    Nat.mul_pos (Nat.mul_pos F.Ppos mp) (Nat.pow_pos (period_pos _)),
    Nat.mul_le_mul (Nat.mul_le_mul p bnd) (Nat.le_refl _),?_⟩
  rintro ⟨a,b⟩ f ⟨c,d⟩ g
  exact Nat.dvd_trans (individual ta tb rays hz f g) (Nat.mul_dvd_mul e (Nat.dvd_refl _))

end ILR.Joint.Direct
