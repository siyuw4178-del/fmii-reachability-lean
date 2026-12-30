import ILR.Bounds.FareyPick
/-! Delayed right-cycle addresses and first hit at the hand. -/
namespace ILR.Joint.Previsit.Reset
open Free Spectrum
open Bridge (Slot red blue shade_len mstep lcmList list_spec list_pos slots slots_len
  front front_zero front_bound aligned_prefix residual color_step front_step)
open Direct (addR addL scaleR scaleL)
variable {a b c d i j k l n m x y r s t p q z h Y : Nat} {A B : Row} {L : List Nat}

namespace Rig
variable {F : Rig} {u v : Node}

theorem early_run (w : (a,b)∈F.B) (il : i<a+b) (h : Nat) :
    let t := 2+(a+b-i)+(a+b)*h
    let s := 1+(a-rev a b F.Y i)+a*h
    F.Run t s (.right a b i) ∧ F.Early a b t s i := by
  have pos := vpos w
  let k := a+b-i+(a+b)*h
  have eq : k+i=a+b+(a+b)*h := by unfold k;omega
  have z : (k+i)%(a+b)=0 := by rw [eq,Nat.add_mul_mod_self_left,Nat.mod_self]
  have v : rev a b F.Y (k+i)=a+a*h := by
    rw [eq,rev_shift (dpos w)]
    simp [rev,Nat.div_self pos]
  have init := Run.step (Run.chain (F:=F) (i:=1) F.length) (.addr w)
  obtain ⟨s,r,e⟩ := right_run (t:=2) (x:=1) w i k (by rw [z];exact init)
  obtain ⟨ax,_⟩ := small_suffix (Y:=F.Y) il
  rw [Nat.mod_eq_of_lt il] at r
  dsimp only
  rw [show 2+(a+b-i)+(a+b)*h=2+k by unfold k;omega,show 1+(a-rev a b F.Y i)+a*h=s by omega]
  exact ⟨r,k,il,rfl,z,e⟩

theorem right_isolated (w : (a,b)∈F.B) (early : F.Early a b t s i)
    (late : F.wait≤t)
    (clean : ∀ p∈F.labels, 0<det a b (F.v p).1 (F.v p).2 →
      Slit p (F.width p) (F.screen t s p)) (u : Node) (e : F.Run t s u) : u=.right a b i := by
  have g := e.sound
  have er := early_error early w
  obtain ⟨big,_,large⟩ := ahead late
  cases u with
  | chain j => obtain ⟨_,_,_⟩ := g;omega
  | left c d j =>
    obtain ⟨l,k,rfl,ct,_⟩ := g
    exact False.elim (apart (F.side _ l _ w) (capL l) (capR w) big
      (main_fast (F:=F) k s ct) er.2)
  | right c d j =>
    obtain ⟨u,_,other|⟨p,k,r,hp,id,time,ct,_,miss,z,h,path,eq⟩⟩ := right_split e
    · have eb := early_error other u
      rcases Int.lt_trichotomy (det a b c d) 0 with less|same|more
      · rw [reverse_det] at less
        exact False.elim (apart (show 0<det c d a b by omega) (capR u) (capR w) big eb.1 er.2)
      · have eq : (a,b)=(c,d) := F.sepB _ w _ u same
        cases eq
        rw [early_slot other early]
      exact False.elim (apart more (capR w) (capR u) big er.1 eb.2)
    have src := (F.fuel _ hp).1
    have bound := same_right src u path (show t=F.L+1+(z+h+1) by omega) ct
    rcases Int.lt_trichotomy (det a b c d) 0 with less|same|more
    · rw [reverse_det] at less
      have z : t*c≤(s+4)*(c+d) := by rw [Nat.add_mul];omega
      exact False.elim (apart (show 0<det c d a b by omega) (capR u) (capR w) big z er.2)
    · have eq : (a,b)=(c,d) := F.sepB _ w _ u same
      cases eq;omega
    exact False.elim (miss (peel id time ct (clean p hp (by rw [id];exact more))))

theorem right_alone (w : (a,b)∈F.B) (l : i<a+b) : F.Addressed (.right a b i) := by
  let need := fun p => 0<det a b (F.v p).1 (F.v p).2
  have req (p : Nat) (hp : p∈F.labels) (h : need p) :
      0<det a b (F.v p).1 (F.v p).2 ∧ ¬(p:Int)∣det a b (F.v p).1 (F.v p).2 :=
    ⟨h,F.chooseB _ hp _ w h⟩
  have h1 := (small_suffix (Y:=F.Y) l).2
  have h2 := rev_bound (Y:=F.Y) (c:=a) (dpos w) i
  unfold tailB at h1
  obtain ⟨h,late,clean⟩ := selected (need:=need)
    (show 1+(a-rev a b F.Y i)≤2+(a+b-i) by omega) F.wait req
  obtain ⟨r,e⟩ := early_run w l h
  have := Nat.le_mul_of_pos_left h (vpos w)
  exact ⟨_,_,by omega,r,right_isolated w e (by omega) clean⟩

def goal (F : Rig) := Node.left F.x F.y 0

theorem first_lower (g : F.Alone t s F.goal) : F.P≤t*F.J := by
  obtain ⟨_,k,eq,ct,e⟩ := g.1.sound
  have div := Nat.dvd_of_mod_eq_zero (show k%F.M=0 from e.symm)
  obtain ⟨m,z⟩ := div
  rw [z] at ct eq
  have fr : front F.x F.y (F.M*m)=F.x*m := by
    simpa [M,front_zero] using front_shift F.Mpos 0 m
  rw [fr] at ct
  by_cases zero : m=0
  · obtain ⟨a,b,h,ne⟩ := F.live
    rw [zero,Nat.mul_zero,Nat.add_zero] at eq ct
    have w := left_run h 0
    rw [front_zero] at w
    have o := g.2 _ (show F.Run t s (.left a b (0%(a+b))) by rw [eq,ct];exact w)
    unfold goal at o
    cases o;contradiction
  have mt := Nat.le_mul_of_pos_left m F.Mpos
  apply Nat.le_of_not_lt
  intro bad
  obtain ⟨p,hp,ok⟩ := F.cover m (by omega) (Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_right F.J (show m≤t by omega)) bad)
  obtain ⟨c,d,j,r⟩ := dispatch hp ok
  rw [←eq,←ct] at r
  have e := g.2 _ r
  cases e

end Rig
end ILR.Joint.Previsit.Reset
