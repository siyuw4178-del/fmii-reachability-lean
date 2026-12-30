import ILR.Bounds.OrbitMachine

namespace ILR.Joint.Direct
open Free Spectrum
open Bridge (Slot red blue shade_len front front_zero color_step mstep lcmList list_spec list_pos aligned_prefix slots slots_len)
variable {a b c d i j k l n m x y r s t p z Y : Nat} {A B : Row} {L : List Nat}
variable {F : Rig} {u v : Node} {q : Slot} {e : Bool}

def Match (F : Rig) (i j : Nat) : Node → Prop
  | .source => i=0 ∧ j=0
  | .hand t => 0<t ∧ t≤F.M ∧ ∃ p, i=F.R p t ∧ j=F.S p t
  | .shade t => 0<t ∧ t≤F.M ∧ i=F.maskRed t ∧ i+j=t
  | .feed t => 0<t ∧ t<F.M ∧ i=F.feedRed t ∧ i+j=t
  | .loc q => ∃ a b, Pass F a b q ∧ i=F.x+a ∧ j=F.y+b
  | .prism z l t => 0<z ∧ z≤F.k ∧ 0<t ∧ t≤F.M ∧ ∃ p, l=p%z ∧
      i=(F.x-1)+F.R p t ∧ j=F.y+1+F.S p t
  | .dead => ∃ k, 0<k ∧ ¬F.Q∣k ∧ i=F.R k F.M ∧ j=F.S k F.M

theorem Run.sound (h : Run F i j u) : Match F i j u := by
  induction h with
  | start => exact ⟨rfl,rfl⟩
  | @step i j r s u v f e ih =>
    have big := F.large
    have pos := F.pos
    have pos' := F.pos'
    cases e with
    | start =>
      obtain ⟨rfl,rfl⟩ := ih
      exact ⟨by decide,by omega,0,by simp [Rig.R];omega,by simp [Rig.S];omega⟩
    | @time t _ _ ht bnd hv eq =>
      obtain ⟨_,_,p,rfl,rfl⟩ := ih
      simp only [Rig.R, Nat.mul_zero, Nat.zero_add] at eq
      exact ⟨by omega,by omega,p,by unfold Rig.R;omega,by unfold Rig.S;omega⟩
    | lap =>
      obtain ⟨_,_,p,rfl,rfl⟩ := ih
      refine ⟨by decide,by omega,p+1,?_,?_⟩
      · unfold Rig.R Rig.M;rw [Nat.mul_succ];omega
      unfold Rig.S Rig.M;rw [Nat.mul_succ];omega
    | @shade t _ _ bnd step eq =>
      refine ⟨by omega,by omega,?_⟩
      by_cases h : t=0
      · subst t
        simp only [prev,if_true,Match] at ih
        simp only [Rig.maskRed,Nat.zero_sub] at eq
        unfold Rig.maskRed;omega
      simp only [prev,if_neg h,Match] at ih
      omega
    | @feed t _ _ bnd step eq =>
      refine ⟨by omega,by omega,?_⟩
      by_cases h : t=0
      · subst t
        simp only [prev,if_true,Match] at ih
        simp only [Rig.feedRed,Nat.zero_sub] at eq
        unfold Rig.feedRed;omega
      simp only [prev,if_neg h,Match] at ih
      omega
    | enter z =>
      obtain ⟨_,_,u,v⟩ := ih
      unfold Rig.feedRed Rig.M at u
      unfold Rig.M at v
      exact ⟨0,0,.start z,by omega,by omega⟩
    | jump z =>
      obtain ⟨a,b,g,m,n⟩ := ih
      exact ⟨_,_,g.step z,by omega,by omega⟩
    | entry hz sz =>
      obtain ⟨_,_,u,v⟩ := ih
      unfold Rig.maskRed Rig.M at u
      unfold Rig.M at v
      exact ⟨hz,sz,by decide,by omega,0,by simp,by simp [Rig.R];omega,by simp [Rig.S];omega⟩
    | @tick z l t _ _ ht bnd hv eq =>
      obtain ⟨hz,sz,_,_,p,rfl,rfl,rfl⟩ := ih
      simp only [Rig.R, Nat.mul_zero, Nat.zero_add] at eq
      exact ⟨hz,sz,by omega,by omega,p,rfl,by unfold Rig.R;omega,by unfold Rig.S;omega⟩
    | spin =>
      obtain ⟨hz,sz,_,_,p,rfl,rfl,rfl⟩ := ih
      refine ⟨hz,sz,by decide,by omega,p+1,mstep _ _,?_,?_⟩
      · unfold Rig.R Rig.M;rw [Nat.mul_succ];omega
      unfold Rig.S Rig.M;rw [Nat.mul_succ];omega
    | @halt z l ban =>
      obtain ⟨hz,sz,_,_,p,rfl,rfl,rfl⟩ := ih
      rw [mstep] at ban
      have n : ¬F.Q∣p+1 := fun h => ban (Nat.mod_eq_zero_of_dvd
        (Nat.dvd_trans (period_dvd hz sz) h))
      obtain ⟨hr,hb⟩ := F.final_col p
      obtain ⟨sr,sb⟩ := F.end_col (p+1)
      rw [Nat.mul_succ] at sr sb
      exact ⟨p+1,by omega,n,by omega,by omega⟩

end ILR.Joint.Direct
