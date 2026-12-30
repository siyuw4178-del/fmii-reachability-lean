import ILRMathlib.Previsit
import ILRMathlib.DirectDyad
import ILR.Bounds.PrevisitDyad

namespace ILR.FMII.System
open ILR.Joint.Free
open ILR.Joint.Direct (threshold)
open ILR.Joint.Previsit (Cap)
variable {n t : Nat}

def PinOnly (A : System n 1) :=
  (∀ v r, A.B₁ v r = if v.val=0 then 1 else 0) ∧ (∀ v r, A.B₂ v r = 0)

theorem pin_only_iff (A : System (n+1) 1) : A.PinOnly ↔ A.Pinned := by
  have h (v : Fin (n+1)) : (v.val=0) = (v=0) := propext ⟨fun e => Fin.ext e,fun e => by rw [e];rfl⟩
  simp only [PinOnly,Pinned,h]

def PinGlobal (n t : Nat) :=
  ∀ (A : System n 1) (hr : A.LocallyReachable), A.PinOnly → A.lri hr ≤ t

theorem pin_exists (hn : 0<n) : PinGlobal n (oneWorst n) :=
  fun A h _ => (one_spec hn).1 A h

noncomputable def pinWorst (n : Nat) :=
  if h : 0<n then Classical.choose (least_exists _ (pin_exists h)) else 1

theorem pin_spec (hn : 0<n) : PinGlobal n (pinWorst n) ∧ ∀ t, PinGlobal n t → pinWorst n≤t := by
  rw [pinWorst,dif_pos hn]
  exact Classical.choose_spec (least_exists _ (pin_exists hn))

theorem pin_range (hn : 2≤n) :
    0<pinWorst n ∧ pinWorst n≤oneWorst n ∧ oneWorst n≤worst n := by
  refine ⟨?_,(pin_spec (by omega : 0<n)).2 _ (pin_exists (by omega)),(one_range (by omega)).2⟩
  cases n with
  | zero => omega
  | succ k =>
    obtain ⟨A,h,p,_⟩ := pinned_extreme (show 0<k by omega)
    exact Nat.lt_of_lt_of_le (A.lri_spec h).1
      ((pin_spec (Nat.succ_pos k)).1 _ h ((pin_only_iff A).mpr p))

theorem pin_attained (hn : 2≤n) :
    ∃ (A : System n 1) (hr : A.LocallyReachable), A.PinOnly ∧ A.lri hr=pinWorst n := by
  obtain ⟨maximal,least⟩ := pin_spec (show 0<n by omega)
  have pos := (pin_range hn).1
  by_contra bad
  have smaller : PinGlobal n (pinWorst n-1) := by
    intro A hr p
    have ne : A.lri hr ≠ pinWorst n := fun e => bad ⟨A,hr,p,e⟩
    have := maximal A hr p
    omega
  have := least _ smaller
  omega

theorem pin_cap (hn : 0<n) : Cap n (pinWorst n) := by
  intro F fa fb h
  obtain ⟨A,hr,r,b,g⟩ := previsit_raw fa fb h
  have l : F.P≤Nat.lcm F.P F.Q := Nat.le_of_dvd
    (Nat.pos_of_ne_zero (Nat.lcm_ne_zero (Nat.ne_of_gt F.Ppos) (Nat.ne_of_gt F.Qpos)))
    (Nat.dvd_lcm_left _ _)
  have z := Nat.le_mul_of_pos_left (Nat.lcm F.P F.Q) F.Mpos
  exact Nat.le_trans (by omega : F.P ≤ A.lri hr) ((pin_spec hn).1 A hr ⟨r,b⟩)

set_option exponentiation.threshold 512 in
/-- Same dimension and one occupied entry in a single input column,
    with a sublinear additive logarithmic loss versus the cut maximum. -/
theorem pinned_compare (hn : threshold (t+3)≤n) :
    ∃ e, e*2^t≤n ∧ e^12≤2^396*n^10*n.log2^21 ∧
      cutValue n≤pinWorst n*2^e ∧ pinWorst n≤oneWorst n ∧
      oneWorst n≤worst n ∧ worst n≤cutValue n*2^e := by
  obtain ⟨_,_,h,_⟩ := ILR.Joint.Direct.choose hn
  have v := h.large
  obtain ⟨pos,left,right⟩ := pin_range (show 2≤n by omega)
  obtain ⟨e,g,p,f,l⟩ := ILR.Joint.Previsit.dyad hn (pin_cap (by omega)) pos
  exact ⟨e,g,p,f,left,right,Nat.le_trans (two_losses v).2 (Nat.mul_le_mul_left _ l)⟩

set_option exponentiation.threshold 512 in
theorem pinned_bits (hn : threshold (t+3)≤n) :
    ∀ m, pinWorst n≤m → m≤worst n →
      bitGap m (cutValue n)*2^t≤n ∧ bitGap m (cutValue n)^12≤2^396*n^10*n.log2^21 := by
  intro m left right
  obtain ⟨e,eps,b,p,_,_,q⟩ := pinned_compare hn
  obtain ⟨_,_,h,_⟩ := ILR.Joint.Direct.choose hn
  have v := h.large
  have mp := Nat.lt_of_lt_of_le (pin_range (by omega : 2≤n)).1 left
  have cp : 0<cutValue n := by
    apply Nat.pos_of_ne_zero
    intro u
    rw [u,Nat.zero_mul] at q
    omega
  have h₁ := length_le cp (Nat.le_trans p (Nat.mul_le_mul_right _ left))
  have h₂ := length_le mp (Nat.le_trans right q)
  have gap : bitGap m (cutValue n)≤e := by unfold bitGap;omega
  exact ⟨Nat.le_trans (Nat.mul_le_mul_right _ gap) eps,Nat.le_trans (Nat.pow_le_pow_left gap _) b⟩

end ILR.FMII.System
