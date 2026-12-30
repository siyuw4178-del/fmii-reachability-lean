import ILR.Bounds.FareySlope
/-! CRT late addresses and left-cycle isolation (including the hand). -/
namespace ILR.Joint.Previsit.Reset
open Free Spectrum
open Bridge (Slot red blue shade_len mstep lcmList list_spec list_pos slots slots_len
  front front_zero front_bound aligned_prefix residual color_step front_step)
open Direct (addR addL scaleR scaleL)
variable {a b c d i j k l n m x y r s t p q z h Y : Nat} {A B : Row} {L : List Nat}

namespace Rig
variable {F : Rig} {u v : Node}
def Alone (F : Rig) (t r : Nat) (u : Node) := F.Run t r u ∧ ∀ v, F.Run t r v → v=u
def Addressed (F : Rig) (u : Node) := ∃ t s, 0<t ∧ F.Alone t s u

def screen (F : Rig) (t s p : Nat) :=
  det s (t-s) (F.v p).1 (F.v p).2 - det (F.L+1) 0 (F.v p).1 (F.v p).2 - F.H p

theorem selected {need : Nat → Prop} (l : s≤t) (T : Nat)
    (ready : ∀ p∈F.labels, need p → 0<det a b (F.v p).1 (F.v p).2 ∧
      ¬(p:Int)∣det a b (F.v p).1 (F.v p).2) :
    ∃ h≥T, ∀ p∈F.labels, need p → Slit p (F.width p)
      (F.screen (t+(a+b)*h) (s+a*h) p) := by
  classical
  let D := fun p => if need p then det a b (F.v p).1 (F.v p).2 else (0:Int)
  have ok (p : Nat) (hp : p∈F.labels) : D p=0 ∨ Prime p ∧ 0<D p ∧ ¬(p:Int)∣D p ∧
      ¬p∣F.J ∧ 0<F.width p ∧ F.width p∣F.J := by
    by_cases h : need p
    · obtain ⟨pr,u⟩ := F.scale _ hp
      rw [show D p=det a b (F.v p).1 (F.v p).2 by simp [D,h]]
      exact .inr ⟨pr,(ready p hp h).1,(ready p hp h).2,u⟩
    exact .inl (by simp [D,h])
  obtain ⟨h,late,_,w⟩ := address F.valid F.jp ok (F.screen t s) T
  refine ⟨h,late,?_⟩
  intro p hp g
  have eq : D p=det a b (F.v p).1 (F.v p).2 := by simp [D,g]
  have r := w p hp (by rw [eq];exact Int.ne_of_gt (ready p hp g).1)
  rw [eq] at r
  have q : t+(a+b)*h-(s+a*h)=t-s+b*h := by rw [Nat.add_mul];omega
  unfold screen at r ⊢
  rw [q,addL s,scaleL]
  apply slit_shift r
  rw [show (det s (t-s) (F.v p).1 (F.v p).2 + det a b (F.v p).1 (F.v p).2*h -
      det (F.L+1) 0 (F.v p).1 (F.v p).2 - F.H p) -
      (det a b (F.v p).1 (F.v p).2*h + (det s (t-s) (F.v p).1 (F.v p).2 -
      det (F.L+1) 0 (F.v p).1 (F.v p).2 - F.H p))=0 by omega]
  exact Int.dvd_zero _

theorem peel (u : F.v p=(c,d)) (time : t=F.L+1+k) (ct : s=F.L+1+r)
    (z : Slit p (F.width p) (F.screen t s p)) :
    Slit p (F.width p) (det r (k-r) c d-F.H p) := by
  rw [screen,u,time,ct,show F.L+1+k-(F.L+1+r)=0+(k-r) by omega,addL] at z
  dsimp only at z
  rwa [show det (F.L+1) 0 c d+det r (k-r) c d-det (F.L+1) 0 c d = det r (k-r) c d by omega] at z

theorem append_bound (hd : 0<d) (r j : Nat) : rev c d Y (r+j)≤rev c d Y j+r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show r+1+j=r+j+1 by omega]
    exact Nat.le_trans (rev_step (Y:=Y) (c:=c) hd _).2 (by omega)

theorem chain_alone (pos : 0<i) (l : i≤F.L) : F.Addressed (.chain i) := by
  refine ⟨i,i,pos,Run.chain l,?_⟩
  intro v hv
  have h := hv.sound
  cases v with
  | chain j => rw [h.2.1]
  | left a b j => obtain ⟨_,k,e,_⟩ := h;omega
  | right c d j =>
    rcases (right_split hv).2.2 with ⟨r,_,u,_,e⟩|⟨_,_,_,_,_,u,_⟩
    · have g := dpos h.1
      have z := append_bound (Y:=F.Y) (c:=c) g r j
      omega
    omega

def wait (F : Rig) := 8*(F.W*F.W)+1+(F.W+3)*(F.W*F.W)+F.L

theorem ahead (h : F.wait≤t) : 8*(F.W*F.W)<t ∧ (F.W+3)*(F.W*F.W)≤t ∧ F.L<t := by
  unfold wait at h;omega

theorem left_alone (u : (a,b)∈F.A) (l : j<a+b) : F.Addressed (.left a b j) := by
  let need := fun p => 0<det (F.u p).1 (F.u p).2 a b
  have req (p : Nat) (hp : p∈F.labels) (h : need p) :
      0<det a b (F.v p).1 (F.v p).2 ∧ ¬(p:Int)∣det a b (F.v p).1 (F.v p).2 :=
    ⟨F.side _ u _ (F.fuel _ hp).2.1,F.chooseA _ hp _ u h⟩
  have z := front_bound (lpos u) j
  obtain ⟨h,late,clean⟩ := selected (need:=need)
    (show F.L+1+front a b j≤F.L+1+j by omega) F.wait req
  let k := j+(a+b)*h
  have k0 : F.wait≤k := by have := Nat.le_mul_of_pos_left h (lpos u);unfold k;omega
  obtain ⟨big,sg,_⟩ := ahead k0
  have base := left_run u k
  rw [show k%(a+b)=j by unfold k;rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l]] at base
  refine ⟨_,_,by omega,base,?_⟩
  intro v e
  have hg := e.sound
  cases v with
  | chain j' => obtain ⟨_,_,_⟩ := hg;omega
  | left c d j' =>
    obtain ⟨w,l',t,r,m⟩ := hg
    have eq : k=l' := by omega
    subst l'
    have speed : det a b c d=0 := by
      rcases Int.lt_trichotomy (det a b c d) 0 with less|same|more
      · rw [reverse_det] at less
        have := lead (show 0<det c d a b by omega) (capL w) (capL u) sg
        omega
      · exact same
      have := lead more (capL u) (capL w) sg
      omega
    have id : (a,b)=(c,d) := F.sepA _ u _ w speed
    cases id
    rw [m]
    unfold k
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l]
  | right c d j' =>
    obtain ⟨w,_,early|⟨p,b',r,hp,id,time,ct,small,miss,_⟩⟩ := right_split e
    · exact False.elim (apart (F.side _ u _ w) (capL u) (capR w)
       (by omega : 8*(F.W*F.W)<F.L+1+k) (main_fast (F:=F) k _ rfl) (early_error early w).2)
    rw [show b'=k by omega] at small
    have origin := (F.fuel _ hp).1
    have active : need p := by
      unfold need
      rcases Int.lt_trichotomy (det (F.u p).1 (F.u p).2 a b) 0 with less|same|more
      · rw [reverse_det] at less
        have := lead (show 0<det a b (F.u p).1 (F.u p).2 by omega)
          (capL u) (capL origin) sg
        omega
      · have id : F.u p=(a,b) := F.sepA _ origin _ u same
        rw [id] at small
        dsimp only at small
        omega
      exact more
    have q := clean p hp active
    apply False.elim
    apply miss
    apply peel id time ct
    rw [show F.L+1+k=F.L+1+j+(a+b)*h by unfold k;omega,
      show front a b k=front a b j+a*h by exact front_shift (lpos u) j h,
      ←Nat.add_assoc]
    exact q

end Rig
end ILR.Joint.Previsit.Reset
