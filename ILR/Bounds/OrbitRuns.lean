import ILR.Bounds.OrbitSound

namespace ILR.Joint.Direct
open Free Spectrum
open Bridge (Slot red blue shade_len front front_zero color_step mstep lcmList list_spec list_pos aligned_prefix slots slots_len)
variable {a b c d i j k l n m x y r s t p z Y : Nat} {A B : Row} {L : List Nat}
variable {F : Rig} {u v : Node} {q : Slot} {e : Bool}

theorem advance (F : Rig) (p : Nat)
    (h : Run F (F.R p 1) (F.S p 1) (.hand 1)) (ht : 0<t) (bnd : t≤F.M) :
    Run F (F.R p t) (F.S p t) (.hand t) := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases z : t=0
    · subst t;exact h
    have pos : 0<t := by omega
    let i := F.R 0 (t+1)-F.R 0 t
    have e : F.R 0 t+i=F.R 0 (t+1) ∧ i≤1 := by
      simp only [i,Rig.R,Nat.mul_zero,Nat.zero_add];omega
    have g := Run.step (ih pos (by omega)) (.time pos (by omega)
      (show i+(1-i)=1 by omega) e.1)
    rw [show F.R p t+i = F.R p (t+1) by unfold Rig.R at *;omega,
        show F.S p t+(1-i) = F.S p (t+1) by unfold Rig.R Rig.S at *;omega] at g
    exact g

theorem hand_run (F : Rig) (p : Nat) (ht : 0<t) (bnd : t≤F.M) :
    Run F (F.R p t) (F.S p t) (.hand t) := by
  apply advance F p _ ht bnd
  have := F.pos
  have := F.large
  induction p with
  | zero => simpa [Rig.R,Rig.S,Nat.min_eq_left (show 1≤F.x by omega),Nat.sub_eq_zero_of_le (show 1≤F.x by omega)] using (Run.step (F:=F) .start .start)
  | succ p ih =>
    have g := Run.step (advance F p ih (by omega : 0<F.M) (Nat.le_refl _)) .lap
    have := F.pos'
    rw [show F.R p F.M+1 = F.R (p+1) 1 by
          unfold Rig.R Rig.M;rw [Nat.mul_succ];omega,
        show F.S p F.M+0 = F.S (p+1) 1 by
          unfold Rig.S Rig.M;rw [Nat.mul_succ];omega] at g
    exact g

theorem bar_run (F : Rig) (t : Nat) (bnd : t≤F.M) :
    Run F (F.maskRed t) (t-F.maskRed t) (prev .shade t) := by
  induction t with
  | zero => simpa [Rig.maskRed,prev] using (Run.start (F:=F))
  | succ t ih =>
    let i := F.maskRed (t+1)-F.maskRed t
    have e : F.maskRed t+i=F.maskRed (t+1) ∧ i≤1 := by
      unfold i Rig.maskRed;omega
    have g := Run.step (ih (by omega)) (.shade (by omega)
      (show i+(1-i)=1 by omega) e.1)
    rw [e.1,show t-F.maskRed t+(1-i) = t+1-F.maskRed (t+1) by
      unfold Rig.maskRed at *;omega] at g
    simpa [prev] using g

theorem feeder_run (F : Rig) (t : Nat) (bnd : t≤F.M-1) :
    Run F (F.feedRed t) (t-F.feedRed t) (prev .feed t) := by
  induction t with
  | zero => simpa [Rig.feedRed,prev] using (Run.start (F:=F))
  | succ t ih =>
    let i := F.feedRed (t+1)-F.feedRed t
    have e : F.feedRed t+i=F.feedRed (t+1) ∧ i≤1 := by
      unfold i Rig.feedRed;omega
    have g := Run.step (ih (by omega)) (.feed (by omega)
      (show i+(1-i)=1 by omega) e.1)
    rw [e.1,show t-F.feedRed t+(1-i) = t+1-F.feedRed (t+1) by
      unfold Rig.feedRed at *;omega] at g
    simpa [prev] using g


theorem enter_run (h : (a,b)∈F.A) : Run F F.x F.y (.loc (.left a b 0)) := by
  have g := feeder_run F (F.M-1) (Nat.le_refl _)
  have := F.large
  have := F.pos
  have := F.pos'
  rw [prev,if_neg (by omega)] at g
  have e := Run.step g (.enter h)
  rw [show F.feedRed (F.M-1)+1=F.x by unfold Rig.feedRed Rig.M;omega,
      show F.M-1-F.feedRed (F.M-1)+0=F.y by unfold Rig.feedRed Rig.M;omega] at e
  exact e

theorem Pass.expand (h : Pass F i j q) : Run F (F.x+i) (F.y+j) (.loc q) := by
  induction h with
  | start h => simpa using enter_run (F:=F) h
  | @step u v e i j f g ih =>
    simpa only [Nat.add_assoc] using Run.step ih (.jump g)

theorem advance_mask (F : Rig) (p : Nat)
    (h : Run F (F.x-1+F.R p 1) (F.y+1+F.S p 1) (.prism z (p%z) 1))
    (ht : 0<t) (bnd : t≤F.M) :
    Run F (F.x-1+F.R p t) (F.y+1+F.S p t) (.prism z (p%z) t) := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases h0 : t=0
    · subst t;exact h
    have pos : 0<t := by omega
    let i := F.R 0 (t+1)-F.R 0 t
    have e : F.R 0 t+i=F.R 0 (t+1) ∧ i≤1 := by
      simp only [i,Rig.R,Nat.mul_zero,Nat.zero_add];omega
    have g := Run.step (ih pos (by omega)) (.tick pos (by omega)
      (show i+(1-i)=1 by omega) e.1)
    rw [Nat.add_assoc,Nat.add_assoc (F.y+1),
        show F.R p t+i = F.R p (t+1) by unfold Rig.R at *;omega,
        show F.S p t+(1-i) = F.S p (t+1) by unfold Rig.R Rig.S at *;omega] at g
    exact g

theorem mask_run (F : Rig) (hz : 0<z) (sz : z≤F.k) (p : Nat) (ht : 0<t) (bnd : t≤F.M) :
    Run F (F.x-1+F.R p t) (F.y+1+F.S p t) (.prism z (p%z) t) := by
  apply advance_mask F p _ ht bnd
  have := F.pos
  have := F.large
  induction p with
  | zero =>
    have a := bar_run F F.M (Nat.le_refl _)
    rw [prev,if_neg (by omega)] at a
    have e := Run.step a (.entry hz sz)
    rw [show F.maskRed F.M+1=F.x-1+F.R 0 1 by simp [Rig.maskRed,Rig.M,Rig.R];omega,
        show F.M-F.maskRed F.M+0=F.y+1+F.S 0 1 by simp [Rig.maskRed,Rig.M,Rig.S];omega] at e
    simpa using e
  | succ p ih =>
    have g := Run.step (advance_mask F p ih (by omega : 0<F.M) (Nat.le_refl _)) .spin
    rw [mstep, Nat.add_assoc, Nat.add_assoc (F.y+1),
        show F.R p F.M+1 = F.R (p+1) 1 by
          unfold Rig.R Rig.M;rw [Nat.mul_succ];omega,
        show F.S p F.M+0 = F.S (p+1) 1 by
          unfold Rig.S Rig.M;rw [Nat.mul_succ];omega] at g
    exact g

theorem covers {k t : Nat} (h : ∀ z, 0<z → z≤k → z∣t) : period k∣t := by
  induction k with
  | zero => exact Nat.one_dvd _
  | succ k ih =>
    rw [period]
    exact Nat.lcm_dvd (ih fun z hz l => h z hz (by omega)) (h _ (by omega) (by omega))

theorem dead_run (F : Rig) (h : ¬F.Q∣k) :
    Run F (F.R k F.M) (F.S k F.M) .dead := by
  have : ∃ z, 0<z ∧ z≤F.k ∧ ¬z∣k := Classical.byContradiction fun g =>
    h (covers fun z p b => Classical.byContradiction (fun e => g ⟨z,p,b,e⟩))
  obtain ⟨z,hz,sz,w⟩ := this
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k≠0 from fun e => w (e ▸ Nat.dvd_zero _))
  have := F.large
  have := F.pos
  have := F.pos'
  have b : (p%z+1)%z≠0 := by rw [mstep];exact fun e => w (Nat.dvd_of_mod_eq_zero e)
  have g := Run.step (mask_run F hz sz p (by omega : 0<F.M-1) (by omega)) (.halt b)
  obtain ⟨hr,hb⟩ := F.final_col p
  obtain ⟨sr,sb⟩ := F.end_col (p+1)
  rw [Nat.mul_succ] at sr sb
  rw [show F.x-1+F.R p (F.M-1)+1=F.R (p+1) F.M by omega,
      show F.y+1+F.S p (F.M-1)+0=F.S (p+1) F.M by omega] at g
  exact g

end ILR.Joint.Direct
