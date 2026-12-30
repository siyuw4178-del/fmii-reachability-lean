import ILR.Bounds.OrbitWalk

namespace ILR.Joint.Direct
open Free Spectrum
open Bridge (Slot red blue shade_len front front_zero color_step mstep lcmList list_spec list_pos aligned_prefix slots slots_len)
variable {a b c d i j k l n m x y r s t p q Y : Nat} {A B : Row} {L : List Nat}

variable {F : Rig} {u v : Slot}

def Proved (F : Rig) (x y : Nat) : Slot → Prop
  | .left a b i => ∃ k, (a,b)∈F.A ∧ x=front a b k ∧ y=k-front a b k ∧ i=k%(a+b)
  | .right c d j => j<d+c ∧ ∀ l, j=l%(d+c) →
      ∃ a b p, p∈F.labels ∧ ∀ r<d+c,
        ¬(p:Int) ∣ det a b (x+(l-front d c l)) (y+front d c l)-D a b c d r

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
      refine ⟨a,b,p,hp,?_⟩
      intro r hr z
      exact ok r hr ((h.shift _ _ _).mp z)
    | @right c d j hb bj =>
      refine ⟨bj,?_⟩
      intro l e
      subst j
      obtain ⟨a,b,p,hp,g⟩ := ih.2 (l+1) (mstep _ _)
      have z := color_step (a:=d) (b:=c) (by omega) l
      refine ⟨a,b,p,hp,?_⟩
      have hx : x+red (decide (d ≤ l % (d+c))) + (l-front d c l) =
          x+(l+1-front d c (l+1)) := by
        simp only [red,blue,decide_eq_true_eq] at z ⊢
        split <;> split at z <;> omega
      have hy : y + blue (decide (d ≤ l % (d+c))) + front d c l = y + front d c (l+1) := by
        simp only [red,blue,decide_eq_true_eq] at z ⊢
        split <;> split at z <;> omega
      rw [hx,hy]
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
    obtain ⟨a,b,p,hp,g⟩ := w.2 j (Nat.mod_eq_of_lt w.1).symm
    apply g j w.1
    have d0 : p∣t := (list_spec _ _).mp dvd _ hp
    rw [addR,scaleR]
    unfold D
    rw [Int.add_sub_cancel]
    exact Int.dvd_trans (Int.ofNat_dvd.mpr d0) ⟨_,Int.mul_comm _ _⟩

theorem pass_iff (F : Rig) (ht : 0<t) (large : F.W*F.W≤t) :
    (∃ u, Pass F (F.x*t) (F.y*t) u) ↔ ¬F.P∣t := by
  exact ⟨fun ⟨_,h⟩ => h.miss ht, pass_of_not_dvd F large⟩

end ILR.Joint.Direct
