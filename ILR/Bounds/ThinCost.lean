import ILR.Bounds.ThinAllocation

namespace ILR.Joint.Direct.Thin
open Free
open Bridge (lcmList list_spec list_pos Fee Tiny absolute present square cube cubeRoot cube_spec
  heavy_light big_cost reduce_row absolute_bound overhead_power)
open Spectrum (Prime)
variable {a b c d i j k l n m x y r s t p q z Y K H0 : Nat} {A B C D' E : Row}
  {f : Nat × Nat → Nat × Nat → Nat}

open Classical

theorem fit (top : Cap n K) (pos : 0<K) (hz : 0<z) (hn : 0<n)
    (ta : Tiny A z) (tb : Tiny B z) (side : Side x y A B)
    (space : A≠[] → B≠[] → mass A+mass B+(x+y)+dirt k≤n)
    (cover : n*(n*n)≤period k) (hj : n<cube (j+1)) :
    Fee absolute A B (smallFee n z j K) := by
  by_cases empty : A=[] ∨ B=[]
  · refine ⟨1,by decide,Nat.mul_pos (Nat.mul_pos pos (Nat.pow_pos (Nat.succ_pos _)))
      (Nat.pow_pos (period_pos _)),?_⟩
    rcases empty with rfl|rfl <;> simp
  have an : A≠[] := fun h => empty (.inl h)
  have bn : B≠[] := fun h => empty (.inr h)
  obtain ⟨a,b,ha⟩ := present an
  obtain ⟨c,d,hb⟩ := present bn
  have pr : 0<x := by
    have g := side.2 _ hb
    by_cases v : x=0
    · simp [v,det] at g;rw [←Int.ofNat_mul] at g;omega
    omega
  have ps : 0<y := by
    have g := side.1 _ ha
    by_cases v : y=0
    · simp [v,det] at g;rw [←Int.ofNat_mul] at g;omega
    omega
  have room := space an bn
  have mass' : mass A+mass B≤n := by omega
  have z' := Nat.mul_le_mul mass' mass'
  have cover' : n*n ≤ period k := Nat.le_trans (Nat.le_mul_of_pos_left _ hn) cover
  let L := (Spectrum.hits z (z*z) (allDets A B)).filter (fun p => decide (Active A B x y p))
  let F : Rig := ⟨A,B,x,y,pr,ps,side,⟨_,_,ha⟩,L,
    fun _ h => of_decide_eq_true (List.mem_filter.mp h).2,k,Nat.le_trans z' cover'⟩
  have p := top F (Nat.le_trans (Nat.mul_le_mul (by omega : x≤n) z') cover) room
  obtain ⟨M,mp,bnd,pay⟩ := wages side (by omega) (by omega) hn hj
  have e := charges side tb pay (K:=F.P) (fun p h act => (list_spec _ F.P).mp
    (Nat.dvd_refl F.P) _ (List.mem_filter.mpr ⟨h,decide_eq_true act⟩))
  refine ⟨F.P*M*period z^3,
    Nat.mul_pos (Nat.mul_pos F.Ppos mp) (Nat.pow_pos (period_pos _)),
    Nat.mul_le_mul (Nat.mul_le_mul p bnd) (Nat.le_refl _),?_⟩
  rintro ⟨a,b⟩ f ⟨c,d⟩ g
  exact Nat.dvd_trans (individual ta tb side hz f g) (Nat.mul_dvd_mul e (Nat.dvd_refl _))

theorem line (h : ∀ u∈A, ∀ v∈B, 0<f u v ∧ f u v≤n*n)
    (hn : 0<n) (cnt : A.length≤r+1) (len : mass B≤n) (j : Nat) (hj : n<cube (j+1)) :
    Fee f A B (heavyFee n r j) := by
  obtain ⟨C,bc,cb,z⟩ := reduce_row j len
  obtain ⟨M,pos,le,pay⟩ := Bridge.charge_line A C
    (f:=f) (n:=n) (fun _ g _ e => h _ g _ (cb e))
  have lhs : C.length ≤ 2*square j := by
    have u := Bridge.quotient_le hj
    unfold square at *
    omega
  have exp := Nat.mul_le_mul lhs cnt
  have room : 2*(C.length*A.length) ≤ 4*(r+1)*square j := by
    rw [Nat.mul_right_comm 4,Nat.mul_assoc 4]
    rw [Nat.mul_assoc 2] at exp
    omega
  refine ⟨M,pos,?_,fun _ e _ g => pay _ e _ (bc g)⟩
  unfold heavyFee
  apply Nat.le_trans le
  rw [Nat.mul_pow, ← Nat.pow_add]
  exact Nat.le_trans (Nat.pow_le_pow_left (Nat.le_succ _) _)
    (Nat.pow_le_pow_right (by omega) (by omega))

def fee (n k j z K : Nat) :=
  heavyFee n (dirt k) j*(heavyFee n 0 j*smallFee n z j K)

theorem tiny (top : Cap n K) (pos : 0<K) (hz : 0<z) (hn : 0<n)
    (ta : Tiny A z) (tb : Tiny B z) (side : Side x y A B)
    (space : mass A+mass B≤n)
    (cover : n*(n*n)≤period k) (hj : n<cube (j+1)) :
    Fee absolute A B (fee n k j z K) := by
  by_cases empty : A=[] ∨ B=[]
  · refine ⟨1,by decide,?_,?_⟩
    · unfold fee heavyFee smallFee
      repeat first | apply Nat.mul_pos | apply Nat.pow_pos | exact pos | exact period_pos _ |
        exact Nat.succ_pos _
    rcases empty with rfl|rfl <;> simp
  obtain ⟨a,b,ha⟩ := present (show A≠[] from fun h => empty (.inl h))
  obtain ⟨c,d,hb⟩ := present (show B≠[] from fun h => empty (.inr h))
  obtain ⟨a',b',c',d',u,v,_,_,rays⟩ := borders side ha hb
  obtain ⟨C,U,ua,ca,ap,uc,ms,up⟩ := free_up u (dirt k)
    (fun _ h => (strict_length (side.1 _ h)).1)
  obtain ⟨D,V,vb,db,bp,vc,mt,vp⟩ := free_up v 0
    (fun _ h => (strict_length (side.2 _ h)).2)
  have z' : Side (a'+c') (b'+d') C D :=
    ⟨fun _ h => rays.1 _ (ca h),fun _ h => rays.2 _ (db h)⟩
  have p := fit top pos hz hn (fun _ g => ta _ (ca g)) (fun _ g => tb _ (db g))
    z' (fun ne ne' => by have := up ne;have := vp ne';omega) cover hj
  have h := absolute_bound side space
  have l : Fee absolute U B (heavyFee n (dirt k) j) :=
    line (fun _ e _ g => h _ (ua e) _ g) hn uc (by omega) j hj
  have r : Fee (fun v u => absolute u v) V C (heavyFee n 0 j) :=
    line (fun _ e _ g => h _ (ca g) _ (vb e)) hn vc (by omega) j hj
  exact l.join (r.join p.flip bp).flip ap

end ILR.Joint.Direct.Thin
