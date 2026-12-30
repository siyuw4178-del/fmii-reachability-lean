import ILR.Bounds.FareyMove

namespace ILR.Joint.Previsit.Reset
open Free Spectrum
open Bridge (Slot red blue shade_len mstep lcmList list_spec list_pos slots slots_len
  front front_zero front_bound aligned_prefix residual color_step front_step)
open Direct (addR addL scaleR scaleL)
variable {a b c d i j k l n m x y r s t p q z h : Nat} {A B : Row} {L : List Nat}

namespace Rig
variable {F : Rig} {u v : Node}
/-- Virtual completion by r right steps removes all winding counters. -/
def Track (F : Rig) (c d t s r : Nat) :=
  (∃ h, t=1+1+h ∧ (h+r)%(c+d)=0 ∧ s+rev c d F.Y r=1+rev c d F.Y (h+r)) ∨
  (∃ p i h, p∈F.labels ∧ F.v p=(c,d) ∧
    t=F.L+1+i+1+h ∧ s+rev c d F.Y r=F.L+1+front (F.u p).1 (F.u p).2 i+rev c d F.Y (h+r) ∧
    Guard (F.u p).1 (F.u p).2 c d F.Y p (F.width p) (F.H p) (i%((F.u p).1+(F.u p).2)) ((h+r)%(c+d)) ∧
    Safe (F.u p).1 (F.u p).2 c d F.Y (i%((F.u p).1+(F.u p).2)) ((h+r)%(c+d)))

def Hit (F : Rig) (t s : Nat) : Node → Prop
  | .chain i => i≤F.L ∧ t=i ∧ s=i
  | .left a b j => (a,b)∈F.A ∧ ∃ k, t=F.L+1+k ∧ s=F.L+1+front a b k ∧ j=k%(a+b)
  | .right c d j => (c,d)∈F.B ∧ j<c+d ∧ ∀ r, j=r%(c+d) → F.Track c d t s r

theorem Track.step (v : 0<d) (h : F.Track c d t s (i+1)) :
    F.Track c d (t+1) (s+(rev c d F.Y (i%(c+d)+1)-rev c d F.Y (i%(c+d)))) i := by
  have e := (red_delta (Y:=F.Y) (c:=c) v i).1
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
        by rw [Nat.zero_add]⟩⟩
    | start h =>
      obtain ⟨_,rfl,rfl⟩ := ih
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
      exact (a (y+1) u).step (dpos h)

def Early (F : Rig) (c d t r i : Nat) :=
  ∃ h, i<c+d ∧ t=1+1+h ∧ (h+i)%(c+d)=0 ∧ r+rev c d F.Y i=1+rev c d F.Y (h+i)

theorem right_split (g : F.Run t s (.right c d j)) :
    (c,d)∈F.B ∧ j<c+d ∧ (F.Early c d t s j ∨
    ∃ p k r, p∈F.labels ∧ F.v p=(c,d) ∧ t=F.L+1+k ∧ s=F.L+1+r ∧
    r<front (F.u p).1 (F.u p).2 k ∧ ¬Slit p (F.width p) (det r (k-r) c d - F.H p) ∧
    ∃ i h, Crossed (F.u p).1 (F.u p).2 c d F.Y i h j r (k-r) ∧ i+h+1=k) := by
  obtain ⟨w,j0,h⟩ := g.sound
  refine ⟨w,j0,?_⟩
  rcases h j (Nat.mod_eq_of_lt j0).symm with ⟨l,h1,h2,h3⟩|⟨p,i,m,hp,e,b,z,guard,safe⟩
  · exact .inl ⟨l,j0,h1,h2,h3⟩
  right
  have tag := (F.fuel p hp).2.2
  rw [e] at tag
  change Window (F.u p).1 (F.u p).2 c d F.x F.y F.Y p (F.width p) at tag
  have v := rev_mon (Y:=F.Y) (c:=c) tag.letter (show j≤m+j by omega)
  have l := front_bound tag.U i
  have d' : rev c d F.Y (m+j) ≤ rev c d F.Y j + m := by
    clear z v guard safe b
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show m+1+j=m+j+1 by omega]
      exact Nat.le_trans (rev_step (Y:=F.Y) (c:=c) tag.letter _).2 (by omega)
  have l1 := rev_bound (Y:=F.Y) (c:=c) tag.letter j
  have l2 := rev_bound (Y:=F.Y) (c:=c) tag.letter (m+j)
  let k := i+m+1
  let r := s-(F.L+1)
  have f : Crossed (F.u p).1 (F.u p).2 c d F.Y i m j r (k-r) :=
    ⟨j0,by unfold r;omega,by unfold tailB k r;omega⟩
  have u := tag.exclude f guard safe
  exact ⟨p,k,r,hp,e,by unfold k;omega,by unfold r;omega,u.2.1,u.2.2,i,m,f,rfl⟩

end Rig
end ILR.Joint.Previsit.Reset
