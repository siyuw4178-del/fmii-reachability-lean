import ILR.Bounds.PrevisitFastRig

namespace ILR.Joint.Previsit
open Free Spectrum
open Bridge (lcmList list_spec list_pos Fee Tiny absolute present square cube cubeRoot cube_spec
  heavy_light big_cost reduce_row absolute_bound overhead_power)
variable {a b c d i j k l n m x y r s t p q z h Y K : Nat} {A B C D : Row} {L S : List Nat}
  {u v : Nat × Nat}

namespace Fast

theorem clean_fee (top : Cap n K) (s : Side x y A B) (ta : Tiny A z) (tb : Tiny B z)
    (hz : 0<z) (hn : 0<n) (space : mass A+mass B+rent z≤n)
    (hj : n<cube (j+1)) (wide : square j≤z) (big : 5≤z) (nz : n≤z*z)
    (low : ∀ v∈B,v.1<v.2) (ha : (a,b)∈A) (hb : (c,d)∈B) :
    Fee absolute A B (Direct.smallFee n z j K) := by
  classical
  obtain ⟨C,csub,cm,ca,cover⟩ := prune A
  obtain ⟨D,dsub,dm,db,cover'⟩ := prune B
  obtain ⟨⟨a',b'⟩,f,_⟩ := cover _ ha
  obtain ⟨⟨c',d'⟩,g,_⟩ := cover' _ hb
  have axis : Side x y C D := ⟨fun _ e => s.1 _ (csub e),fun _ e => s.2 _ (dsub e)⟩
  have ct : Tiny C z := fun _ e => ta _ (csub e)
  have dt : Tiny D z := fun _ e => tb _ (dsub e)
  obtain ⟨r,l,r0,l0,_,short,ray⟩ := Direct.short_axis ct dt axis f g
  have r' : Side (r*2) (l*2) C D := by
    constructor
    · intro a m
      rw [Direct.scaleR]
      exact Int.mul_pos (ray.1 _ m) (by decide)
    intro v m
    rw [Direct.scaleL]
    exact Int.mul_pos (ray.2 _ m) (by decide)
  let tags := (labels A B z).filter fun p => decide (Works C D (r*2) (l*2) p)
  have nd : (labels A B z).Nodup := filtered _ List.nodup_range
  have ok (p : Nat) (h : p∈tags) :
      z<p ∧ Prime p ∧ Works C D (r*2) (l*2) p := by
    obtain ⟨v,w⟩ := List.mem_filter.mp h
    exact ⟨(valid_hit v).1.1,(valid_hit v).1.2.1,of_decide_eq_true w⟩
  have bound := output top ca db ct dt (fun _ e => low _ (dsub e)) r' ⟨_,_,f⟩
    (by omega) (by omega) (by omega) hj wide big nz (by omega) (filtered _ nd) ok
  have room := (show 4*z≤rent z by unfold rent;omega)
  obtain ⟨M,u,v,pay⟩ := Direct.wages (mirror_side r') (by rw [mirror_mass];omega)
    (by omega) hn hj
  have charge : volume (labels A B z)∣lcmList tags*M := by
    apply all_divide nd (fun _ e => (valid_hit e).1.2.1)
    intro p h
    obtain ⟨w,a',v',b',e⟩ := seen s ta tb cover cover' h
    by_cases q : (p:Int)∣det (r*2) (l*2) v'.1 v'.2
    · have u' := pay v'.2 v'.1 (List.mem_map.mpr ⟨v',b',rfl⟩)
      rw [twist] at u'
      exact Nat.dvd_trans (Nat.dvd_trans (Int.natAbs_dvd_natAbs.mpr q) u') (Nat.dvd_mul_left _ _)
    have pr := (valid_hit h).1
    have use := tag_min r' dt pr.2.1 pr.1 a' b' e q
    exact Nat.dvd_trans ((list_spec _ _).mp (Nat.dvd_refl (lcmList tags)) p
      (List.mem_filter.mpr ⟨h,decide_eq_true use⟩)) (Nat.dvd_mul_right _ _)
  have pos : 0<lcmList tags := list_pos _ (fun p e => by have := (ok p e).1;omega)
  refine ⟨lcmList tags*M*period z^3,Nat.mul_pos (Nat.mul_pos pos u) (Nat.pow_pos (period_pos _)),
    Nat.mul_le_mul (Nat.mul_le_mul bound v) (Nat.le_refl _),?_⟩
  rintro ⟨a,b⟩ f ⟨c,d⟩ g
  exact Nat.dvd_trans (Direct.individual ta tb s hz f g) (Nat.mul_dvd_mul charge (Nat.dvd_refl _))

theorem fit (top : Cap n K) (pos : 0<K) (hz : 0<z) (hn : 0<n)
    (ta : Tiny A z) (tb : Tiny B z) (side : Side x y A B)
    (space : mass A+mass B+rent z≤n)
    (big : 5≤z) (nz : n≤z*z) (wide : square j≤z) (hj : n<cube (j+1)) :
    Fee absolute A B (Direct.smallFee n z j K) := by
  by_cases empty : A=[] ∨ B=[]
  · refine ⟨1,by decide,Nat.mul_pos (Nat.mul_pos pos (Nat.pow_pos (Nat.succ_pos _)))
      (Nat.pow_pos (period_pos _)),?_⟩
    rcases empty with rfl|rfl <;> simp
  obtain ⟨a,b,ha⟩ := present (show A≠[] from fun h => empty (.inl h))
  obtain ⟨c,d,hb⟩ := present (show B≠[] from fun h => empty (.inr h))
  by_cases h : x≤y
  · exact clean_fee top side ta tb hz hn space hj wide big nz (fun _ e => low_side side h e) ha hb
  have g := mirror_side side
  apply mirror_back
  apply clean_fee (a:=d) (b:=c) (c:=b) (d:=a) top g (mirror_short tb) (mirror_short ta)
    hz hn (by rw [mirror_mass,mirror_mass];omega) hj wide big nz
    (fun _ e => low_side g (by omega) e)
  · exact List.mem_map.mpr ⟨(c,d),hb,rfl⟩
  exact List.mem_map.mpr ⟨(a,b),ha,rfl⟩

end Fast
end ILR.Joint.Previsit
