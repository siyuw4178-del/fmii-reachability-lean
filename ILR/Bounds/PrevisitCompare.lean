import ILR.Bounds.PrevisitEarly

namespace ILR.Joint.Previsit
open Free Spectrum
open Bridge (Slot red blue shade_len mstep lcmList list_spec list_pos slots slots_len
  front front_zero front_bound aligned_prefix residual color_step front_step)
open Direct (addR addL scaleR scaleL)
variable {a b c d i j k l n m x y r s t p q z h : Nat} {A B : Row} {L : List Nat}

theorem fraction (h : 0<det a b c d) : c*(a+b)<a*(c+d) := by
  rw [det,←Int.ofNat_mul,←Int.ofNat_mul] at h
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_comm c a,Nat.mul_comm c b]
  omega

theorem widen (h : 0<det a b c d) (l : t*a≤r*(a+b)) :
    t*c≤r*(c+d) := by
  apply Nat.le_of_mul_le_mul_right _ (strict_length h).1
  rw [Nat.mul_assoc,Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_lt (fraction h)))
  rw [←Nat.mul_assoc,Nat.mul_comm (c+d),←Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ l

theorem reverse_det (a b c d : Nat) : det a b c d= -det c d a b := by
  rw [det,det,Int.mul_comm (↑c),Int.mul_comm (↑d)];omega

theorem front_upper (v : 0<c+d) (k : Nat) : (c+d)*front c d k≤c*k+(c+d)*(c+d) := by
  have m := Nat.mod_lt k v
  have g := congrArg (fun t => c*t) (Nat.mod_add_div k (c+d))
  dsimp only at g
  rw [Nat.mul_add,Nat.mul_left_comm c (c+d)] at g
  have f := Nat.mul_le_mul_left (c+d) (show min c (k%(c+d))≤c+d by omega)
  rw [front,Nat.mul_add]
  omega

theorem lead (h : 0<det a b c d) (u : a+b≤n) (v : c+d≤n)
    (large : (n+3)*(n*n)≤k) : front c d k+2<front a b k := by
  have v0 := (strict_length h).2
  have u0 := (strict_length h).1
  have high := Nat.mul_le_mul_left (c+d) (aligned_prefix a b k)
  have low := Nat.mul_le_mul_left (a+b) (front_upper v0 k)
  have sep := Nat.mul_le_mul_right k (fraction h)
  rw [Nat.succ_mul] at sep
  have g := Nat.mul_le_mul u v
  have g0 := Nat.mul_pos u0 v0
  have big := Nat.mul_lt_mul_of_pos_right (show c+d+2<n+3 by omega) g0
  have big' := Nat.mul_le_mul_left (n+3) g
  rw [←Nat.mul_assoc,Nat.mul_comm (c+d) a,←Nat.mul_assoc,Nat.mul_comm (c+d) (a+b)] at high
  rw [Nat.mul_add,←Nat.mul_assoc,←Nat.mul_assoc,Nat.mul_comm (a+b) c,←Nat.mul_assoc] at low
  apply Nat.lt_of_mul_lt_mul_left (a:=(a+b)*(c+d))
  rw [Nat.mul_add]
  rw [Nat.mul_comm (c+d+2),Nat.mul_add] at big
  omega

namespace Rig
variable {F : Rig}
theorem early_lower (e : F.Early c d t r i) (w : (c,d)∈F.B)
    (f : F.Early a b t s j) (u : (a,b)∈F.B)
    (lower : F.addr c d<F.addr a b) : r<s := by
  obtain ⟨H,U,e1,e2,_,cap⟩ := early_error e (vpos w)
  obtain ⟨J,V,f1,f2,base,_⟩ := early_error f (vpos u)
  have v : 0<det a b c d := F.order _ w _ u lower
  have b' := widen v base
  have lt := (low w).1
  let Δ := F.addr a b-F.addr c d
  have m : H=J+2*Δ := by unfold Δ;omega
  have d' : 0<Δ := by unfold Δ;omega
  have z := Nat.mul_le_mul_left Δ (show 2*c≤c+d by omega)
  rw [Nat.mul_left_comm] at z
  rw [m,Nat.add_mul J, Nat.mul_assoc] at cap
  have p := Nat.le_mul_of_pos_left (c+d) d'
  have q : U<V+2*Δ := by
    apply Nat.lt_of_mul_lt_mul_right (a:=c+d)
    rw [Nat.add_mul,Nat.mul_assoc]
    omega
  unfold Δ at *
  omega

theorem early_unique (e : F.Early c d t r i) (w : (c,d)∈F.B)
    (f : F.Early a b t r j) (u : (a,b)∈F.B) :
    (c,d)=(a,b) ∧ i=j := by
  have l : F.addr c d=F.addr a b := by
    have t := early_lower e w f u
    have t' := early_lower f u e w
    omega
  have s : (c,d)=(a,b) := F.unique _ w _ u l
  cases s
  exact ⟨rfl,early_slot e f⟩

theorem early_late (e : F.Early c d (F.L+2+k) r i) (w : (c,d)∈F.B)
    (h : 0<det a b c d) : r<F.L+front a b k := by
  obtain ⟨J,V,f1,f2,_,cap⟩ := early_error e (vpos w)
  obtain ⟨f,_,_,u⟩ := low w
  have space := F.space
  let Δ := F.L-2*F.addr c d
  have m : J=k+(Δ+1) := by unfold Δ;omega
  have d' : 3≤Δ := by unfold Δ;omega
  have a0 := aligned_prefix a b k
  rw [Nat.mul_comm a,Nat.mul_comm (a+b)] at a0
  have b' := widen h a0
  have z := Nat.mul_le_mul_left (Δ+1) (show 2*c≤c+d by omega)
  have p := Nat.mul_le_mul_right (c+d) (show 3≤Δ by omega)
  rw [m,Nat.add_mul k] at cap
  rw [Nat.mul_left_comm,Nat.succ_mul Δ (c+d)] at z
  have q : V<front a b k+Δ := by
    apply Nat.lt_of_mul_lt_mul_right (a:=c+d)
    rw [Nat.add_mul]
    omega
  unfold Δ at *
  omega

theorem smaller (h : 0<det a b c d) (k0 : 0<k) :
    front c d ((c+d)*k)<front a b ((c+d)*k) := by
  have v := (strict_length h).2
  have s := front_shift v 0 k
  rw [Nat.zero_add,front_zero,Nat.zero_add] at s
  have u := Nat.mul_lt_mul_of_pos_right (fraction h) k0
  rw [Nat.mul_comm c (a+b),Nat.mul_assoc,Nat.mul_assoc] at u
  rw [s]
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le u (aligned_prefix a b _))

end Rig
end ILR.Joint.Previsit
