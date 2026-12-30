import ILR.Bounds.FareyTransfer
/-! The six early clocks require q>x/y, not q>x. -/
namespace ILR.Joint.Previsit.Reset
open Free Spectrum
open Bridge (front front_zero front_bound aligned_prefix residual front_step color_step red blue)
open Direct (addR addL scaleR scaleL bound afford after_setup)
variable {a b c d i j k l n m x y r s t p q z h f g B Y K U V X : Nat} {H : Int}
noncomputable section


def Ready (u v : Nat × Nat) (x y Y p m : Nat) (H : Int) (t : Nat) :=
  ∃ i h r, Crossed u.1 u.2 v.1 v.2 Y i h r (x*t) (y*t) ∧
    Guard u.1 u.2 v.1 v.2 Y p m H (i%(u.1+u.2)) ((h+r)%(v.1+v.2)) ∧
    Safe u.1 u.2 v.1 v.2 Y (i%(u.1+u.2)) ((h+r)%(v.1+v.2))

theorem rev_zero (Y j : Nat) : rev 0 1 Y j=0 := by simp [rev,Nat.mod_one]

theorem fast_window (pr : Prime p) (left : x<p*y) (red : 0<x) :
    Window p 1 0 1 x y Y p 1 := by
  have hp := pr.1
  refine ⟨?_,?_,?_,by decide,by omega,?_,?_⟩
  · rw [det,←Int.ofNat_mul,←Int.ofNat_mul,Nat.one_mul];omega
  · simp only [det,Int.ofNat_zero,Int.ofNat_one,Int.mul_one,Int.mul_zero,Int.sub_zero];omega
  · simp only [det,Int.ofNat_zero,Int.ofNat_one,Int.mul_one,Int.mul_zero,Int.sub_zero];omega
  · simp [det]
  intro Z
  refine ⟨?_,slit_cover⟩
  intro h
  obtain ⟨s,l,m⟩ := h 0 (by decide)
  simp [show s=0 by omega] at m
  rwa [show projection 0 1 Y 0+Z-projection 0 1 Y 0=Z by omega] at m

theorem shadow (h : 0<i) (l : i<p) :
    Guard p 1 0 1 Y p 1 0 i 0 ∧ Safe p 1 0 1 Y i 0 := by
  refine ⟨?_,?_⟩
  · intro r _ d
    simp [slit_one,cross,projection,det,rev_zero,Fast.start (Nat.le_of_lt l)] at d
    exact Nat.not_le_of_lt l (Nat.le_of_dvd h (Int.ofNat_dvd.mp d))
  intro k r _
  have e := Fast.prefix_mono (a:=p) (b:=1) (by omega) (show i+1≤i+k+1 by omega)
  rw [Fast.start (show i+1≤p by omega)] at e
  simp [rev_zero,Fast.start (Nat.le_of_lt l)]
  omega

/-- The synthetic pair (p,1) → (0,1) works already on the first clock lap.
No cubic transient and no long synchronized gate are charged to this pair. -/
theorem fast (t0 : 0<t) (xp : x<p*y) (pr : Prime p) (clean : ¬p∣x)
    (miss : ¬p∣t) : Ready (p,1) (0,1) x y Y p 1 0 t := by
  have hp := pr.1
  have e := Nat.mod_add_div (x*t) p
  have v := Nat.mod_lt (x*t) (show 0<p by omega)
  have pos : 0<x*t%p := by
    by_cases d : x*t%p=0
    · exact False.elim (miss (strip pr clean
        (Nat.dvd_of_mod_eq_zero d)))
    omega
  let i := x*t%p+(p+1)*(x*t/p)
  have f : front p 1 i=x*t := by
    rw [show i=x*t%p+(p+1)*(x*t/p) from rfl,front_shift (by omega),Fast.start (Nat.le_of_lt v)]
    exact e
  have a : i%(p+1)=x*t%p := by
    rw [show i=x*t%p+(p+1)*(x*t/p) from rfl,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]
  have b := shadow (Y:=Y) pos v
  have d : x*t/p<y*t := Nat.div_lt_of_lt_mul (by rw [←Nat.mul_assoc];exact Nat.mul_lt_mul_of_pos_right xp t0)
  have z : i=x*t+x*t/p := by unfold i;rw [Nat.add_mul,Nat.one_mul];omega
  refine ⟨i,y*t-x*t/p-1,0,?_,?_,?_⟩
  · simp only [Crossed,rev_zero,tailB,f,Nat.mul_zero,Nat.zero_div,Nat.add_zero,Nat.sub_zero]
    rw [z,Nat.add_sub_cancel_left]
    exact ⟨by decide,trivial,by omega⟩
  · simpa only [a,Nat.zero_add,Nat.mod_one] using (show Guard p 1 0 1 Y p 1 0 (i%(p+1)) 0 from a.symm ▸ b.1)
  · simpa only [a,Nat.zero_add,Nat.mod_one] using (show Safe p 1 0 1 Y (i%(p+1)) 0 from a.symm ▸ b.2)


end
end ILR.Joint.Previsit.Reset
