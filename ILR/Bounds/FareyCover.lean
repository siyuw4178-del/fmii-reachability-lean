import ILR.Bounds.FareyHole
/-! Guard cutouts for the short and long determinant regimes.
In the second case the integration over terminal phases uses only
the two extreme projections, not a false density assumption. -/
namespace ILR.Joint.Previsit.Reset
open Free Spectrum
variable {a b c d i j k l n m x y r s t p q z h f g B Y K U V X : Nat}

variable {Z W : Int} {F : Nat → Int}

def Slit (p m : Nat) (Z : Int) := ∃ r<m, (↑(p*m):Int)∣Z-r

def Covered (p m V : Nat) (F : Nat → Int) (Z : Int) :=
  ∀ i<V, ∃ j<V, Slit p m (F i + Z - F j)

theorem reduce (pd : 0<d) (Z : Int) : ∃ z<d, (d:Int)∣Z-z := by
  refine ⟨(Z%d).toNat,?_,?_⟩
  · have := Int.emod_lt Z (b:=(d:Int)) (by omega)
    rw [Int.natAbs_ofNat] at this;omega
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),Int.dvd_iff_emod_eq_zero,
    ←Int.emod_eq_emod_iff_emod_sub_eq_zero,Int.emod_emod]

theorem slit_shift (s : Slit p m Z) (h : (↑(p*m):Int)∣W-Z) : Slit p m W := by
  obtain ⟨r,hr,e⟩ := s
  exact ⟨r,hr,by rw [show W-r=W-Z+(Z-r) by omega];exact Int.dvd_add h e⟩

theorem slit_one : Slit p 1 Z ↔ (p:Int)∣Z := by
  constructor
  · rintro ⟨r,h,e⟩
    rw [Nat.mul_one,show r=0 by omega,Int.ofNat_zero,Int.sub_zero] at e
    exact e
  intro e
  exact ⟨0,by decide,by simpa only [Nat.mul_one,Int.ofNat_zero,Int.sub_zero]⟩

theorem slit_cover (ok : Slit p m Z) : Covered p m V F Z := by
  exact fun i l => ⟨i,l,by rwa [show F i+Z-F i=Z by omega]⟩

theorem low_cover (v : 0<V) (pr : Prime p) (init : F 0=0)
    (hole : ∀ r<V, ¬(p:Int)∣(d:Int)-F r) (ok : Covered p 1 V F Z) : Slit p 1 Z := by
  have hp : 0<p := Nat.lt_trans (by decide) pr.1
  obtain ⟨z,l,dv⟩ := reduce hp Z
  have f : Tail.Frozen p V z F := by
    intro i h
    obtain ⟨j,w,a⟩ := ok _ h
    refine ⟨j,w,?_⟩
    rw [show F i + (z:Int) - F j = F i+Z-F j-(Z-z) by omega]
    exact Int.dvd_sub (slit_one.mp a) dv
  rcases pr.2 _ (Nat.gcd_dvd_left p z) with g|g
  · obtain ⟨j,r,n⟩ := f.step hp _ v d
    rw [init,g,Int.ofNat_one,Int.one_mul,Int.zero_add] at n
    exact False.elim (hole j r n)
  have rd := Nat.gcd_dvd_right p z
  rw [g] at rd
  apply slit_one.mpr
  rw [show Z=Z-z+z by omega]
  exact Int.dvd_add dv (Int.ofNat_dvd.mpr rd)

theorem ends (F : Nat → Int) (v : 0<V) :
    ∃ i<V, ∃ j<V, ∀ k<V, F i≤F k ∧ F k≤F j := by
  induction V with
  | zero => omega
  | succ V ih =>
    by_cases z : V=0
    · rw [z]
      exact ⟨0,by decide,0,by decide,fun k h => by rw [show k=0 by omega];omega⟩
    obtain ⟨i,il,j,jl,h⟩ := ih (by omega)
    let a := if F V<F i then V else i
    let b := if F j<F V then V else j
    have aa : a≤V ∧ F a≤F i ∧ F a≤F V := by unfold a;split <;> omega
    have bb : b≤V ∧ F j≤F b ∧ F V≤F b := by unfold b;split <;> omega
    refine ⟨a,by omega,b,by omega,?_⟩
    intro k h'
    by_cases r : k=V
    · rw [r];omega
    have := h k (by omega)
    omega

theorem zero_small (dv : (d:Int)∣Z) (lo : -(d:Int)<Z) (hi : Z<d) : Z=0 := by
  have q := Int.natAbs_dvd_natAbs.mpr dv
  rw [Int.natAbs_ofNat] at q
  by_cases z : Z=0
  · exact z
  have := Nat.le_of_dvd (by omega) q
  omega

theorem high_cover (v : 0<V) (room : 6*V+m ≤ p*m)
    (band : ∀ i<V, -(V:Int)<F i ∧ F i<2*(V:Int))
    (ok : Covered p m V F Z) : Slit p m Z := by
  obtain ⟨i,il,j,jl,h⟩ := ends F v
  obtain ⟨z,l,dv⟩ := reduce (show 0<p*m by omega) Z
  obtain ⟨s,sl,r,rl,rd⟩ := ok i il
  have low := band i il
  have high := band j jl
  have s1 := h s sl
  have u := Int.dvd_sub rd dv
  rw [show F i+Z-F s-r-(Z-z)= F i+(z:Int)-F s-r by omega] at u
  have ze := zero_small u (by omega) (by omega)
  obtain ⟨t,tl,w,wl,wd⟩ := ok j jl
  have s2 := h t tl
  have u := Int.dvd_sub wd dv
  rw [show F j+Z-F t-w-(Z-z)= F j+(z:Int)-F t-w by omega] at u
  have ze' := zero_small u (by omega) (by omega)
  exact ⟨z,by omega,dv⟩

noncomputable def footprint (c d B j : Nat) := det (pen c d B j) (j-pen c d B j) c d

theorem footprint_band (pos : 0<d) (B : Nat) (j : Nat) (h : j<c+d) :
    -(↑(c+d):Int)<footprint c d B j ∧ footprint c d B j<2*(↑(c+d):Int) := by
  have v : 0<c+d := by omega
  have e := neg_band v (B:=B) (j:=j) rfl rfl
  have f := pos_band v pos (B:=B) (j:=j) rfl rfl (Nat.le_of_lt h)
  rw [footprint,det,←Int.ofNat_mul,←Int.ofNat_mul];omega

theorem near_profile (pr : Prime p) (cert : Near a b c d m p B) (Z : Int) :
    Covered p 1 (c+d) (footprint c d B) Z ↔ Slit p 1 Z := by
  have pd := cert.room
  exact ⟨low_cover (by omega) pr (by simp [footprint,det])
    (fun r h => cert.open_slot r (Nat.le_of_lt h)),slit_cover⟩

theorem far_profile (pd : 0<d) (large : 8*(c+d)<p*m) (pr : 5≤p) (B : Nat) (Z : Int) :
    Covered p m (c+d) (footprint c d B) Z ↔ Slit p m Z := by
  have := Nat.mul_le_mul_right m pr
  exact ⟨high_cover (by omega) (by omega) (footprint_band pd B),slit_cover⟩

end ILR.Joint.Previsit.Reset
