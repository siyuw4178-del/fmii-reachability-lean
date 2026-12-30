import ILR.Bounds.PrevisitCRT
namespace ILR.Joint.Previsit
open Free Spectrum
open Bridge (Slot red blue shade_len mstep lcmList list_spec list_pos slots slots_len
  front front_zero front_bound aligned_prefix residual color_step front_step)
open Direct (addR addL scaleR scaleL)
variable {a b c d i j k l n m x y r s t p q z h : Nat} {A B : Row} {L : List Nat}

def Ready (u v : Nat × Nat) (x y p t : Nat) := 
  ∃ i h r, Crossed u.1 u.2 v.1 v.2 i h r (x*t) (y*t) ∧
    Guard u.1 u.2 v.1 v.2 p (i%(u.1+u.2)) ((h+r)%(v.1+v.2)) ∧
    Safe u.1 u.2 v.1 v.2 (i%(u.1+u.2)) ((h+r)%(v.1+v.2))

def Universal (L : List Nat) (u v : Nat → Nat × Nat) (x y : Nat) :=
  ∀ t, 0<t → ¬lcmList L∣t → ∃ p∈L, Ready (u p) (v p) x y p t

namespace Fast
theorem prefix_mono (h : 0<a+b) (l : i≤j) : front a b i≤front a b j := by
  induction j with
  | zero => rw [show i=0 by omega];exact Nat.le_refl _
  | succ j ih =>
    by_cases same : i=j+1
    · rw [same];exact Nat.le_refl _
    exact Nat.le_trans (ih (by omega)) (front_step h j).1

theorem start (l : i≤p) : front p 1 i=i := by
  unfold front
  rw [Nat.div_eq_of_lt (show i<p+1 by omega),Nat.mod_eq_of_lt (show i<p+1 by omega),
    Nat.mul_zero,Nat.zero_add,Nat.min_eq_right l]

theorem shadow (h : 0<i) (l : i<p) :
    Guard p 1 0 1 p i 0 ∧ Safe p 1 0 1 i 0 := by
  refine ⟨?_,?_⟩
  · intro r _ d
    simp [cross,projection,det,rev,start (Nat.le_of_lt l)] at d
    exact Nat.not_le_of_lt l (Nat.le_of_dvd h (Int.ofNat_dvd.mp d))
  intro k r _
  have e := prefix_mono (a:=p) (b:=1) (by omega) (show i+1≤i+k+1 by omega)
  rw [start (show i+1≤p by omega)] at e
  simp [rev,start (Nat.le_of_lt l)]
  omega

/-- The synthetic pair (p,1) → (0,1) works already on the first clock lap.
No cubic transient and no long synchronized gate are charged to this pair. -/
theorem fast (t0 : 0<t) (x0 : 0<x) (y0 : 0<y) (xp : x<p) (pr : Prime p)
    (miss : ¬p∣t) : Ready (p,1) (0,1) x y p t := by
  have e := Nat.mod_add_div (x*t) p
  have v := Nat.mod_lt (x*t) (show 0<p by omega)
  have pos : 0<x*t%p := by
    by_cases d : x*t%p=0
    · exact False.elim (miss (strip pr (fun u => Nat.not_le_of_lt xp (Nat.le_of_dvd x0 u))
        (Nat.dvd_of_mod_eq_zero d)))
    omega
  let i := x*t%p+(p+1)*(x*t/p)
  have f : front p 1 i=x*t := by
    rw [show i=x*t%p+(p+1)*(x*t/p) from rfl,front_shift (by omega),start (Nat.le_of_lt v)]
    exact e
  have a : i%(p+1)=x*t%p := by
    rw [show i=x*t%p+(p+1)*(x*t/p) from rfl,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]
  have b := shadow pos v
  have d : x*t/p<t := Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right xp t0)
  have l := Nat.le_mul_of_pos_left t y0
  have z : i=x*t+x*t/p := by unfold i;rw [Nat.add_mul,Nat.one_mul];omega
  refine ⟨i,y*t-x*t/p-1,0,?_,?_,?_⟩
  · simp only [Crossed,rev,tailB,f,Nat.mul_zero,Nat.zero_div,Nat.add_zero,Nat.sub_zero]
    rw [z,Nat.add_sub_cancel_left]
    exact ⟨by decide,trivial,by omega⟩
  · simpa only [a,Nat.zero_add,Nat.mod_one] using (show Guard p 1 0 1 p (i%(p+1)) 0 from a.symm ▸ b.1)
  · simpa only [a,Nat.zero_add,Nat.mod_one] using (show Safe p 1 0 1 (i%(p+1)) 0 from a.symm ▸ b.2)

end Fast
end ILR.Joint.Previsit
