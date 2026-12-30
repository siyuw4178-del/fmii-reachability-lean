import ILR.Bounds.TailWalk

namespace ILR.Joint.Tail
open Free Spectrum
open Direct (addL scaleL)
open Bridge (Slot red blue shade_len front front_zero color_step mstep lcmList list_spec list_pos aligned_prefix slots slots_len)
variable {a b c d i j k l n m x y r s t p q Y : Nat} {A B : Row} {L : List Nat}

variable {F : Rig} {u v : Slot}

def Proved (F : Rig) (x y : Nat) : Slot → Prop
  | .left a b i => ∃ k, (a,b)∈F.A ∧ x=front a b k ∧ y=k-front a b k ∧ i=k%(a+b)
  | .right c d j => j<d+c ∧ ∀ l, j=l%(d+c) →
      ∃ p, p∈F.labels ∧ ∀ r<d+c,
        ¬(p:Int) ∣ det (x+(l-bent F.Y d c l)) (y+bent F.Y d c l) c d-proj F.Y c d r

theorem Pass.sound (h : Pass F x y u) : Proved F x y u := by
  induction h with
  | start h => exact ⟨0,h,(front_zero _ _).symm,by simp,(Nat.zero_mod _).symm⟩
  | @step u v e x y f g ih =>
    cases g with
    | @left a b i ha bnd =>
      obtain ⟨k,_,rfl,rfl,rfl⟩ := ih
      have eq := color_step (a:=a) (b:=b) (by omega) k
      exact ⟨k+1,ha,eq.1.symm,eq.2.symm,mstep _ _⟩
    | @jump a b c d i j p ha hb bi bj hp h ok =>
      obtain ⟨k,_,rfl,rfl,rfl⟩ := ih
      refine ⟨bj,?_⟩
      intro l e
      subst j
      refine ⟨p,hp,?_⟩
      intro r hr z
      exact ok r hr ((h.shift _ _ _).mp z)
    | @right c d j hb bj d0 c0 =>
      refine ⟨bj,?_⟩
      intro l e
      subst j
      obtain ⟨p,hp,g⟩ := ih.2 (l+1) (mstep _ _)
      have z := bent_turn d0 c0 F.Y l
      refine ⟨p,hp,?_⟩
      rw [show x+red (edge F.Y d c (l%(d+c)))+(l-bent F.Y d c l) =
         x+(l+1-bent F.Y d c (l+1)) by omega,
        show y+blue (edge F.Y d c (l%(d+c)))+bent F.Y d c l = y+bent F.Y d c (l+1) by omega]
      exact g

theorem no_left (ha : (a,b)∈F.A) (ht : 0<t)
    (r : F.x*t=front a b k) (s : F.y*t=k-front a b k) : False := by
  have pa := F.side.1 _ ha
  have h := Bridge.front_bound (strict_length pa).1 k
  dsimp at h
  have f := aligned_prefix a b k
  rw [←r,show k=F.x*t+F.y*t by omega,Nat.mul_add,Nat.add_mul,
    ←Nat.mul_assoc,←Nat.mul_assoc,←Nat.mul_assoc] at f
  have v : b*F.x<a*F.y := by
    change 0<det a b F.x F.y at pa
    rw [det,←Int.ofNat_mul,←Int.ofNat_mul] at pa
    omega
  have := Nat.mul_lt_mul_of_pos_right v ht
  omega

/-- No early exit test: the arithmetic guard is tested at every right slot,
    not just at the distinguished zero. -/
theorem Pass.miss (h : Pass F (F.x*t) (F.y*t) u) (ht : 0<t) : ¬F.P∣t := by
  intro dvd
  have w := h.sound
  cases u with
  | left a b i =>
    obtain ⟨k,ha,r,s,_⟩ := w
    exact no_left ha ht r s
  | right c d j =>
    obtain ⟨p,hp,g⟩ := w.2 j (Nat.mod_eq_of_lt w.1).symm
    apply g j w.1
    have d0 : p∣t := (list_spec _ _).mp dvd _ hp
    rw [addL,scaleL]
    unfold proj
    rw [Int.add_sub_cancel]
    exact Int.dvd_trans (Int.ofNat_dvd.mpr d0) ⟨_,Int.mul_comm _ _⟩

variable {q : Slot}

def Rig.pool (F : Rig) := slots .left F.A ++ slots .right F.B

theorem left_mem (ha : (a,b)∈F.A) (hi : i<a+b) : Slot.left a b i ∈ F.pool :=
  List.mem_append.mpr (.inl (List.mem_flatMap.mpr
    ⟨(a,b),ha,List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩⟩))

theorem right_mem (hb : (c,d)∈F.B) (hj : j<d+c) : Slot.right c d j ∈ F.pool :=
  List.mem_append.mpr (.inr (List.mem_flatMap.mpr
    ⟨(c,d),hb,List.mem_map.mpr ⟨j,List.mem_range.mpr (by dsimp;omega),rfl⟩⟩))

theorem Pass.mem (h : Pass F i j q) : q∈F.pool := by
  cases h with
  | start e => exact left_mem e (strict_length (F.side.1 _ e)).1
  | step _ g =>
    cases g with
    | left ha hi => exact left_mem ha (Nat.mod_lt _ (by omega))
    | right hb hj _ _ => exact right_mem hb hj
    | jump _ hb _ hj _ _ _ => exact right_mem hb hj


def Rig.R (F : Rig) (p t : Nat) := F.x*p+min t F.x
def Rig.S (F : Rig) (p t : Nat) := F.y*p+(t-F.x)

theorem Rig.length (F : Rig) (p t : Nat) : F.R p t+F.S p t=F.M*p+t := by
  unfold R S M;rw [Nat.add_mul];omega


end ILR.Joint.Tail
