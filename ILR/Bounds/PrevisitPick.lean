import ILR.Bounds.PrevisitRows

namespace ILR.Joint.Previsit
open Free Spectrum
open Bridge (lcmList list_spec list_pos Fee Tiny absolute present square cube cubeRoot cube_spec
  heavy_light big_cost reduce_row absolute_bound overhead_power)
variable {a b c d i j k l n m x y r s t p q z h Y K : Nat} {A B C D : Row} {L S : List Nat}
  {u v : Nat × Nat}

def mirror (A : Row) := A.map Prod.swap

theorem mirror_mass (A : Row) : mass (mirror A)=mass A := by
  simp [mass,mirror,List.map_map,Function.comp_def,Nat.add_comm]

theorem mirror_short (g : Tiny A z) : Tiny (mirror A) z := by
  intro v h
  obtain ⟨w,m,rfl⟩ := List.mem_map.mp h
  rw [Prod.fst_swap,Prod.snd_swap,Nat.add_comm]
  exact g _ m

theorem twist (a b c d : Nat) : det d c b a=det a b c d := by
  simp only [det,Int.mul_comm]

theorem mirror_side (f : Side x y A B) : Side y x (mirror B) (mirror A) := by
  constructor
  · intro v h
    obtain ⟨⟨c,d⟩,m,rfl⟩ := List.mem_map.mp h
    exact (twist x y c d).symm ▸ (f.2 _ m)
  intro u h
  obtain ⟨⟨a,b⟩,m,rfl⟩ := List.mem_map.mp h
  exact (twist a b x y).symm ▸ (f.1 _ m)

theorem mirror_back (g : Fee absolute (mirror B) (mirror A) K) : Fee absolute A B K := by
  obtain ⟨P,p,w,h⟩ := g
  refine ⟨P,p,w,?_⟩
  rintro ⟨a,b⟩ e ⟨c,d⟩ z
  have k := h _ (List.mem_map.mpr ⟨(c,d),z,rfl⟩) _ (List.mem_map.mpr ⟨(a,b),e,rfl⟩)
  change (det d c b a).natAbs∣P at k
  rwa [twist] at k

theorem low_side (s : Side x y A B) (l : x≤y) (m : (c,d)∈B) : c<d := by
  have g : 0<det x y c d := s.2 _ m
  rw [det,←Int.ofNat_mul,←Int.ofNat_mul] at g
  apply Nat.lt_of_not_ge
  intro e
  have := Nat.mul_le_mul l e
  omega

theorem transfer_left (pr : Prime p) (h : 0<a+b) (small : a+b<p) (same : det a b i j=0)
    (dv : (p:Int)∣det a b c d) : (p:Int)∣det i j c d := by
  have e := orientation a b i j c d
  rw [same,Int.mul_zero,Int.zero_add] at e
  have f := Int.dvd_trans dv (Int.dvd_mul_left ((i:Int)+j) _)
  rw [e,←Int.ofNat_add] at f
  have d := Int.natAbs_dvd_natAbs.mpr f
  rw [Int.natAbs_mul] at d
  exact Int.natAbs_dvd_natAbs.mp (strip pr (fun u => Nat.not_le_of_lt small (Nat.le_of_dvd h u)) d)

theorem transfer_right (pr : Prime p) (h : 0<c+d) (small : c+d<p) (same : det c d i j=0)
    (dv : (p:Int)∣det a b c d) : (p:Int)∣det a b i j := by
  rw [flip_det,Int.dvd_neg] at dv ⊢
  exact transfer_left pr h small same dv

noncomputable def labels (A B : Row) (z : Nat) := hits z (z*z) (allDets A B)

theorem seen (s : Side x y A B) (ta : Tiny A z) (tb : Tiny B z)
    (ca : ∀ u∈A,∃ v∈C,wedge u v=0) (db : ∀ u∈B,∃ v∈D,wedge u v=0)
    (hit : p∈labels A B z) : ∃ u∈C, ∃ v∈D, (p:Int)∣wedge u v := by
  obtain ⟨hz,pr,t,l,_,e⟩ := (valid_hit hit).1
  obtain ⟨⟨a,b⟩,ha,f⟩ := List.mem_flatMap.mp l
  obtain ⟨⟨c,d⟩,hb,rfl⟩ := List.mem_map.mp f
  have h := (strict_length (s.1 _ ha)).1
  have k := (strict_length (s.2 _ hb)).2
  have pos : 0<det a b c d := cut_increasing h k (s.1 _ ha) (s.2 _ hb)
  have g := Int.ofNat_dvd.mpr e
  dsimp only at g
  rw [Int.toNat_of_nonneg (Int.le_of_lt pos)] at g
  obtain ⟨u,i,f⟩ := ca _ ha
  obtain ⟨v,j,w⟩ := db _ hb
  exact ⟨u,i,v,j,transfer_right pr k (Nat.lt_of_le_of_lt (tb _ hb) hz) w
    (transfer_left pr h (Nat.lt_of_le_of_lt (ta _ ha) hz) f g)⟩

def Pick (A B : Row) (x y p : Nat) (u v : Nat × Nat) :=
  u∈A ∧ v∈B ∧ Tag u.1 u.2 v.1 v.2 x y p ∧
    ∀ w∈A, 0<wedge u w → ¬(p:Int)∣wedge w v

def Works (A B : Row) (x y p : Nat) := ∃ u v, Pick A B x y p u v

theorem tag_min (s : Side x y A B) (t : Tiny B z) (pr : Prime p) (hz : z<p)
    (hu : u∈A) (hv : v∈B) (d : (p:Int)∣wedge u v) (e : ¬(p:Int)∣det x y v.1 v.2) :
    Works A B x y p := by
  obtain ⟨_,_,a,b,_,⟨f,g⟩,q⟩ := extremes
    (S:=fun i j => (i,j)∈A ∧ (p:Int)∣det i j v.1 v.2) (n:=mass A)
    (fun _ _ h => ⟨(strict_length (s.1 _ h.1)).1,mass_ge h.1⟩) ⟨hu,d⟩
  have j := s.1 _ f
  have k := s.2 _ hv
  refine ⟨(a,b),v,f,hv,⟨j,k,cut_increasing (strict_length j).1 (strict_length k).2 j k,
    pr,Nat.lt_of_le_of_lt (t _ hv) hz,g,e⟩,?_⟩
  rintro ⟨i,l⟩ z h bad
  have u : 0≤det i l a b := (q i l ⟨z,bad⟩).2
  rw [flip_det] at u
  change 0<det a b i l at h;omega

end ILR.Joint.Previsit
