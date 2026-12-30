import ILR.Bounds.PrevisitMove

namespace ILR.Joint.Previsit
open Free Spectrum
open Bridge (Slot red blue shade_len mstep lcmList list_spec list_pos slots slots_len
  front front_zero front_bound aligned_prefix residual color_step front_step)
open Direct (addR addL scaleR scaleL)
variable {a b c d i j k l n m x y r s t p q z h : Nat} {A B : Row} {L : List Nat}

namespace Rig
variable {F : Rig} {u v : Node}
/-- Virtual completion by r right steps removes all winding counters. -/
def Track (F : Rig) (c d t s r : Nat) :=
  (∃ h, t=2*F.addr c d+1+h ∧ (h+r)%(c+d)=0 ∧ s+rev c d r=2*F.addr c d+rev c d (h+r)) ∨
  (∃ p i h, p∈F.labels ∧ F.v p=(c,d) ∧
    t=F.L+2+i+1+h ∧ s+rev c d r=F.L+2+front (F.u p).1 (F.u p).2 i+rev c d (h+r) ∧
    Guard (F.u p).1 (F.u p).2 c d p (i%((F.u p).1+(F.u p).2)) ((h+r)%(c+d)) ∧
    Safe (F.u p).1 (F.u p).2 c d (i%((F.u p).1+(F.u p).2)) ((h+r)%(c+d)))

def Hit (F : Rig) (t s : Nat) : Node → Prop
  | .chain i => i≤F.L ∧ t=i ∧ s=i
  | .R => t=F.L+1 ∧ s=F.L+1
  | .B => t=F.L+1 ∧ s=F.L
  | .dead => (t=F.L+2 ∧ s=F.L+1) ∨
     ∃ k, t=F.L+2+k ∧ s=F.clock 1 k ∧ k%F.M=0 ∧ ¬F.Q∣k/F.M
  | .pulse q i j => q∈F.slotsQ ∧ ∃ k, t=F.L+2+k ∧ s=F.clock q k ∧
       i=(k/F.M)%q ∧ j=k%F.M
  | .left a b j => (a,b)∈F.A ∧ ∃ k, t=F.L+2+k ∧ s=F.L+2+front a b k ∧ j=k%(a+b)
  | .right c d j => (c,d)∈F.B ∧ j<c+d ∧ ∀ r, j=r%(c+d) → F.Track c d t s r

theorem Track.step (v : 0<c+d) (h : F.Track c d t s (i+1)) :
    F.Track c d (t+1) (s+(rev c d (i%(c+d)+1)-rev c d (i%(c+d)))) i := by
  have e := (red_delta v i).1
  rcases h with ⟨l,h1,h2,h3⟩|⟨p,k,l,g,f,h1,h2,h3,h4⟩
  · left
    refine ⟨l+1,by omega,?_,?_⟩ <;> rw [show l+1+i=l+(i+1) by omega] <;> omega
  right
  refine ⟨p,k,l+1,g,f,by omega,?_⟩
  rw [show l+1+i=l+(i+1) by omega]
  exact ⟨by omega,h3,h4⟩

theorem Run.sound (f : F.Run t r u) : F.Hit t r u := by
  induction f with
  | start => exact ⟨Nat.zero_le _,rfl,rfl⟩
  | @step u v i t r w z ih =>
    cases z with
    | chain l =>
      obtain ⟨_,rfl,rfl⟩ := ih
      exact ⟨l,rfl,rfl⟩
    | @addr c d h =>
      obtain ⟨_,rfl,rfl⟩ := ih
      exact ⟨h,vpos h,fun r e => .inl ⟨0,rfl,by rw [Nat.zero_add];exact e.symm,
        by rw [Nat.zero_add];omega⟩⟩
    | partR | partB =>
      obtain ⟨_,rfl,rfl⟩ := ih
      exact ⟨rfl,rfl⟩
    | terminal =>
      obtain ⟨rfl,rfl⟩ := ih
      exact .inl ⟨rfl,rfl⟩
    | hand =>
      obtain ⟨rfl,rfl⟩ := ih
      exact ⟨List.mem_cons_self,0,rfl,by rw [zero];rfl,rfl,rfl⟩
    | @gate q l =>
      obtain ⟨rfl,rfl⟩ := ih
      have := F.strong _ l
      exact ⟨List.mem_cons_of_mem _ l,0,rfl,by rw [zero,if_neg (show q≠1 by omega)],rfl,rfl⟩
    | @pulse q k s h g =>
      obtain ⟨_,l,rfl,rfl,eq,ph⟩ := ih
      have b := phase_next_eq ph eq
      exact ⟨h,l+1,rfl,step_eq ph eq g,b.2,b.1⟩
    | @block q k h g =>
      obtain ⟨_,l,rfl,rfl,eq,ph⟩ := ih
      obtain ⟨a,b⟩ := phase_next_eq ph eq
      rw [leave,a,b] at g
      exact .inr ⟨l+1,rfl,exit h g.1 g.2,g.1,
         fun e => g.2 (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans
          ((list_spec _ _).mp (Nat.dvd_refl _) _ h) e))⟩
    | start h =>
      obtain ⟨rfl,rfl⟩ := ih
      exact ⟨h,0,rfl,by rw [front_zero],by simp⟩
    | @spin a b i h l =>
      obtain ⟨_,k,rfl,rfl,rfl⟩ := ih
      exact ⟨h,k+1,rfl,by rw [(color_step (lpos h) k).1,Nat.add_assoc],mstep _ _⟩
    | @bridge a b c d i j p hp e f h l guard safe =>
      obtain ⟨_,k,rfl,rfl,rfl⟩ := ih
      have v := (F.fuel p hp).2.1
      rw [f] at v
      refine ⟨v,l,?_⟩
      intro y g
      right
      refine ⟨p,k,0,hp,f,rfl,?_⟩
      rw [e,Nat.zero_add,←g]
      exact ⟨rfl,guard,safe⟩
    | @right c d j h l =>
      obtain ⟨_,_,a⟩ := ih
      refine ⟨h,l,?_⟩
      intro y e
      have u : (j+1)%(c+d)=(y+1)%(c+d) := by rw [e,mstep]
      rw [e]
      exact (a (y+1) u).step (vpos h)

theorem right_split (g : F.Run t s (.right c d j)) :
    (c,d)∈F.B ∧ j<c+d ∧ (F.Early c d t s j ∨
    ∃ p k r, p∈F.labels ∧ F.v p=(c,d) ∧ t=F.L+2+k ∧ s=F.L+2+r ∧
    r<front (F.u p).1 (F.u p).2 k ∧ ¬ (p:Int) ∣ det r (k-r) c d) := by
  obtain ⟨w,j0,h⟩ := g.sound
  refine ⟨w,j0,?_⟩
  rcases h j (Nat.mod_eq_of_lt j0).symm with ⟨l,h1,h2,h3⟩|⟨p,i,m,hp,e,b,z,guard,safe⟩
  · exact .inl ⟨l,j0,h1,h2,h3⟩
  right
  have tag := (F.fuel p hp).2.2
  rw [e] at tag
  change Tag (F.u p).1 (F.u p).2 c d F.x F.y p at tag
  have v := rev_mon tag.V (show j≤m+j by omega)
  have l := front_bound tag.U i
  have d' : rev c d (m+j) ≤ rev c d j + m := by
    clear z v guard safe b
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show m+1+j=m+j+1 by omega]
      exact Nat.le_trans (rev_step tag.V _).2 (by omega)
  have l1 := rev_bound tag.V j
  have l2 := rev_bound tag.V (m+j)
  let k := i+m+1
  let r := s-(F.L+2)
  have f : Crossed (F.u p).1 (F.u p).2 c d i m j r (k-r) :=
    ⟨j0,by unfold r;omega,by unfold tailB k r;omega⟩
  have u := tag.exclude f guard safe
  exact ⟨p,k,r,hp,e,by unfold k;omega,by unfold r;omega,u.2⟩

end Rig
end ILR.Joint.Previsit
