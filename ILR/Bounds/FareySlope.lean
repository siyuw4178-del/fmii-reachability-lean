import ILR.Bounds.FareySound

/-! Uniform late separation; in particular no claim is made that
every right-cycle phase can be isolated before the clock starts. -/
namespace ILR.Joint.Previsit.Reset
open Free Spectrum
open Bridge (Slot red blue shade_len mstep lcmList list_spec list_pos slots slots_len
  front front_zero front_bound aligned_prefix residual color_step front_step)
open Direct (addR addL scaleR scaleL)
variable {a b c d i j k l n m x y r s t p q z h Y : Nat} {A B : Row} {L : List Nat}

theorem apart (speed : 0<det a b c d) (u : a+b≤n) (v : c+d≤n)
    (late : 8*(n*n)<t) (fast : t*a≤(s+4)*(a+b)) (slow : s*(c+d)≤t*c+4*(c+d)) :
    False := by
  have sep := Nat.mul_le_mul_right t (fraction speed)
  rw [Nat.succ_mul] at sep
  have s1 : t*(a*(c+d)) ≤ (s+4)*((a+b)*(c+d)) := by
    have y := Nat.mul_le_mul_right (c+d) fast
    rw [Nat.mul_assoc,Nat.mul_assoc] at y
    exact y
  have s2 := Nat.mul_le_mul_right (a+b) slow
  rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_comm (c+d) (a+b)] at s2
  rw [Nat.add_mul] at s1
  rw [Nat.mul_comm _ t,Nat.mul_comm (a*(c+d)) t] at sep
  have g := Nat.mul_le_mul u v
  omega

theorem rev_low (hd : 0<d) (j : Nat) :
    j*c<rev c d Y j*(c+d)+(c+d) := by
  let B := 8*(c+d)/Y
  let i := j%(c+d)
  have g := neg_band (B:=B) (j:=i) (show 0<c+d by omega) rfl rfl
  have w := pen_le c d B i
  rw [Nat.sub_mul] at g
  have q := Nat.mul_le_mul_right c w
  have r : j*c=i*c+c*(j/(c+d))*(c+d) := by
    have e := congrArg (fun k => k*c) (Nat.mod_add_div j (c+d))
    dsimp only at e
    rw [Nat.add_mul,Nat.mul_comm ((c+d)*_), Nat.mul_left_comm c, ←Nat.mul_assoc,
      Nat.mul_comm (c+d), Nat.mul_assoc c, Nat.mul_comm (c+d) (j/(c+d)),←Nat.mul_assoc] at e
    exact e.symm
  change _ <(pen c d B i+c*(j/(c+d)))*(c+d)+(c+d)
  rw [r,Nat.add_mul,Nat.mul_add (pen c d B i)];omega

namespace Rig
variable {F : Rig} {u v : Node}

theorem capL (g : (a,b)∈F.A) : a+b≤F.W := Nat.le_trans (mass_ge g) (Nat.le_add_right _ _)
theorem capR (g : (c,d)∈F.B) : c+d≤F.W := Nat.le_trans (mass_ge g) (Nat.le_add_left _ _)

theorem early_error (h : F.Early c d t s j) (w : (c,d)∈F.B) :
    t*c≤(s+4)*(c+d) ∧ s*(c+d)≤t*c+4*(c+d) := by
  obtain ⟨l,_,rfl,_,e⟩ := h
  have h1 := rev_low (c:=c) (Y:=F.Y) (dpos w) (l+j)
  have h2 := rev_high (c:=c) (Y:=F.Y) (dpos w) (l+j)
  have h3 := rev_low (c:=c) (Y:=F.Y) (dpos w) j
  have h4 := rev_high (c:=c) (Y:=F.Y) (dpos w) j
  rw [Nat.add_mul] at h1 h2
  have h5 := congrArg (fun r => r*(c+d)) e
  dsimp only at h5
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul] at h5
  rw [Nat.add_mul (1+1),Nat.add_mul s]
  omega

theorem same_right (u : (a,b)∈F.A) (w : (c,d)∈F.B)
    (path : Crossed a b c d F.Y i h j r k) (et : t=F.L+1+(i+h+1))
    (er : s=F.L+1+r) : t*c+4*(c+d)<s*(c+d) := by
  have cp := dpos w
  have space : 8*(c+d)≤F.L*d := F.space _ w
  have lead : i*c≤front a b i*(c+d) := widen (F.side _ u _ w)
    (by rw [Nat.mul_comm i a,Nat.mul_comm (front a b i)];exact aligned_prefix a b i)
  have h1 := rev_low (c:=c) (Y:=F.Y) cp (h+j)
  have h2 := rev_high (c:=c) (Y:=F.Y) cp j
  rw [Nat.add_mul] at h1
  have e := congrArg (fun r => r*(c+d)) path.2.1
  dsimp only at e
  rw [Nat.add_mul,Nat.add_mul] at e
  rw [et,er,Nat.add_mul (F.L+1),Nat.add_mul (F.L+1),Nat.add_mul (i+h),Nat.add_mul i,
    Nat.succ_mul F.L,Nat.succ_mul F.L,Nat.mul_add F.L,Nat.one_mul]
  omega

theorem main_fast (t s : Nat) (eq : s=F.L+1+front a b t) :
    (F.L+1+t)*a≤(s+4)*(a+b) := by
  have h := aligned_prefix a b t
  have u := Nat.mul_le_mul_left (F.L+1) (show a≤a+b by omega)
  rw [Nat.add_mul,Nat.mul_comm t a,eq,Nat.add_mul _ 4,Nat.add_mul (F.L+1),Nat.mul_comm (front _ _ _)]
  omega

theorem early_slot (u : F.Early c d t s i) (v : F.Early c d t s j) : i=j := by
  obtain ⟨k,l,g,h,_⟩ := u
  obtain ⟨b,r,e,f,_⟩ := v
  rw [show b=k by omega] at f
  have hz : (↑(c+d):Int)∣(i:Int)-j := by
    rw [show (i:Int)-j=↑(k+i)-↑(k+j) by omega,Int.dvd_iff_emod_eq_zero,
      ←Int.emod_eq_emod_iff_emod_sub_eq_zero];omega
  have := zero_small hz (by omega) (by omega)
  omega

end Rig
end ILR.Joint.Previsit.Reset
