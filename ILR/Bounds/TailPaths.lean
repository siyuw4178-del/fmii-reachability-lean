import ILR.Bounds.TailMachine

namespace ILR.Joint.Tail.Thin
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


theorem gate_run (F : Rig) (hz : 0<z) (sz : z≤F.k) (r : Nat) :
    Run F (r+1) 0 (.gate z (r%z)) := by
  induction r with
  | zero => simpa using (Run.step (F:=F) .start (.entry hz sz))
  | succ r ih => rw [←mstep];exact ih.step .spin

theorem dead_run (F : Rig) (bad : ¬F.Q∣a) (hb : 0<b) :
    Run F (a+1) b .dead := by
  have : ∃ z, 0<z ∧ z≤F.k ∧ ¬z∣a := Classical.byContradiction fun g =>
    bad (Direct.covers fun z p b => Classical.byContradiction (fun e => g ⟨z,p,b,e⟩))
  obtain ⟨z,hz,sz,w⟩ := this
  have ok : a%z≠0 := fun h => w (Nat.dvd_of_mod_eq_zero h)
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases g : b=0
    · subst b;exact (gate_run F hz sz a).step (.halt ok)
    exact (ih (by omega)).step .fill

theorem expand (h : Pass F i j q) : Run F (i+1) j (.loc q) := by
  induction h with
  | start b => exact .step .start (.enter b)
  | step _ t ih =>
    rw [Nat.add_right_comm _ _ 1]
    exact ih.step (.jump t)

theorem clock (F : Rig) (k : Nat) : F.R k 1=F.x*k+1 ∧ F.S k 1=F.y*k := by
  have := F.pos
  unfold Rig.R Rig.S;omega

def Alone (F : Rig) (i j : Nat) (u : Node) :=
  Run F i j u ∧ ∀ v, Run F i j v → v=u

theorem only_hand (hk : 0<k) (dvd : trigger F∣k)
    (f : Run F (F.x*k+1) (F.y*k) u) : u=.hand 1 := by
  have h := f.sound
  have pos := Nat.mul_pos F.pos' hk
  obtain ⟨hp,hq⟩ := (trigger_spec F k).mp dvd
  clear f
  cases u with
  | source => simp only [Match] at h;omega
  | hand t =>
    obtain ⟨ht,z,p,o,q⟩ := h
    have eq := F.length p t
    have eq' : F.M*k+1=F.M*p+t := by rw [←eq, Rig.M,Nat.add_mul];omega
    by_cases v : k≤p
    · have := Nat.mul_le_mul_left F.M v
      rw [show t=1 by omega]
    have l := Nat.mul_le_mul_left F.M (show p+1≤k by omega)
    rw [Nat.mul_succ] at l;omega
  | loc s =>
    obtain ⟨i,w,r⟩ := h
    rw [show i=F.x*k by omega] at w
    exact False.elim (w.miss hk hp)
  | gate z l => have := h.2.2.1;omega
  | dead =>
    obtain ⟨_,a,g,bad⟩ := h
    rw [show a=F.x*k by omega] at bad
    contradiction
  | block => exact False.elim h

theorem enough (F : Rig) : Alone F (F.x*trigger F+1) (F.y*trigger F) (.hand 1) := by
  have z := hand_run F (trigger F) (by decide : 0<1) (by have := F.large;omega)
  rw [(clock F _).1,(clock F _).2] at z
  exact ⟨z,fun _ f => only_hand (trigger_pos F) (Nat.dvd_refl _) f⟩

/-- The first isolated target need not wait a full P turns: bound the
    determinant loss by a right-side toll and a fixed stabilizer bill. -/
theorem isolation (safe : Safe F) (k : Nat)
    (h : Alone F (F.x*k+1) (F.y*k) (.hand 1)) :
    0<k ∧ F.P∣F.toll*k*F.tax := by
  have hk : 0<k := by
    by_cases e : k=0
    · subst k
      obtain ⟨a,b,g⟩ := F.live
      rw [Nat.mul_zero,Nat.mul_zero] at h
      cases h.2 _ (expand (.start g))
    omega
  have q : F.Q∣F.x*k := Classical.byContradiction fun m => by
    cases h.2 _ (dead_run F m (Nat.mul_pos F.pos' hk))
  have cost := safe.late hk q
  refine ⟨hk,Classical.byContradiction fun bad => ?_⟩
  obtain ⟨u,v⟩ := pass_of_not_dvd F cost bad
  cases h.2 _ (expand v)

theorem first (safe : Safe F) (h : Alone F i j (.hand 1)) : F.P ≤ F.toll*(i+j)*F.tax := by
  obtain ⟨_,_,p,rfl,rfl⟩ := h.1.sound
  rw [(clock F p).1,(clock F p).2] at h
  obtain ⟨hp,hd⟩ := isolation safe p h
  rw [F.length]
  have b := Nat.le_mul_of_pos_left p (show 0<F.M by have := F.large;omega)
  exact Nat.le_trans (Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos F.toll_pos hp) F.tax_pos) hd)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))

end ILR.Joint.Tail.Thin
