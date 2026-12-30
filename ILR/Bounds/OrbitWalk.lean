import ILR.Bounds.OrbitConstruct

namespace ILR.Joint.Direct
open Free Spectrum
open Bridge (Slot red blue shade_len front front_zero color_step mstep lcmList list_spec list_pos aligned_prefix slots slots_len)
variable {a b c d i j k l n m x y r s t p q Y : Nat} {A B : Row} {L : List Nat}

structure Rig where
  A : Row
  B : Row
  x : Nat
  y : Nat
  pos : 0<x
  pos' : 0<y
  side : Side x y A B
  live : ∃ a b, (a,b)∈A
  labels : List Nat
  fuel : ∀ p∈labels, ∃ a b c d, (a,b)∈A ∧ (c,d)∈B ∧ Tag a b c d x y p
  k : Nat
  cover : (mass A+mass B)*(mass A+mass B) ≤ period k

def Rig.W (F : Rig) := mass F.A + mass F.B
def Rig.P (F : Rig) := lcmList F.labels
def Rig.Q (F : Rig) := period F.k
def Rig.M (F : Rig) := F.x+F.y

theorem Rig.Ppos (F : Rig) : 0<F.P := by
  apply list_pos
  intro p hp
  obtain ⟨_,_,_,_,_,_,g⟩ := F.fuel p hp
  have := g.pr.1;omega

theorem Rig.large (F : Rig) : 2≤F.M := by
  have := F.pos;have := F.pos';unfold M;omega

theorem fits (h : (a,b)∈A) : a+b≤mass A := by
  induction A with
  | nil => contradiction
  | cons u Z ih =>
    rw [show mass (u::Z) = u.1+u.2+mass Z by simp [mass]]
    rcases List.mem_cons.mp h with rfl|ht
    · exact Nat.le_add_right _ _
    exact Nat.le_trans (ih ht) (Nat.le_add_left _ _)

inductive Turn (F : Rig) : Slot → Bool → Slot → Prop where
  | left {a b i} : (a,b)∈F.A → i<a+b →
      Turn F (.left a b i) (decide (i<a)) (.left a b ((i+1)%(a+b)))
  | right {c d j} : (c,d)∈F.B → j<d+c →
      Turn F (.right c d ((j+1)%(d+c))) (decide (d≤j)) (.right c d j)
  | jump {a b c d i j p} : (a,b)∈F.A → (c,d)∈F.B → i<a+b → j<d+c →
      p∈F.labels → Tag a b c d F.x F.y p → guard a b c d p i j →
      Turn F (.left a b i) true (.right c d j)

inductive Pass (F : Rig) : Nat → Nat → Slot → Prop where
  | start {a b} : (a,b)∈F.A → Pass F 0 0 (.left a b 0)
  | step {u v e i j} : Pass F i j u → Turn F u e v →
      Pass F (i+red e) (j+blue e) v

variable {F : Rig}
theorem left_run (h : 0<a+b) (ha : (a,b)∈F.A) (i : Nat) :
    Pass F (front a b i) (i-front a b i) (.left a b (i%(a+b))) := by
  induction i with
  | zero => simpa [front_zero] using (Pass.start (F:=F) ha)
  | succ i ih =>
    have x := Pass.step ih (.left ha (Nat.mod_lt i h))
    rw [mstep] at x
    rw [(color_step h i).2,(color_step h i).1]
    exact x

theorem right_run (h : 0<d+c) (hb : (c,d)∈F.B) (j : Nat)
    (f : Pass F x y (.right c d (j%(d+c)))) :
    Pass F (x+(j-front d c j)) (y+front d c j) (.right c d 0) := by
  induction j generalizing x y with
  | zero => simpa [front_zero] using f
  | succ j ih =>
    rw [← mstep] at f
    have x := ih (Pass.step f (.right hb (Nat.mod_lt j h)))
    rw [(color_step h j).2,(color_step h j).1]
    simp only [red,blue,decide_eq_true_eq] at x ⊢
    by_cases t : j%(d+c)<d
    · simp only [if_pos t,if_neg (Nat.not_le.mpr t), Nat.add_zero, Nat.add_assoc,
        Nat.add_comm 1] at x ⊢;exact x
    simp only [if_neg t,if_pos (Nat.le_of_not_lt t), Nat.add_zero, Nat.add_assoc,
        Nat.add_comm 1] at x ⊢;exact x


theorem go_right (h : 0<d+c) (hb : (c,d)∈F.B) (r j : Nat)
    (f : Pass F x y (.right c d ((r+j)%(d+c)))) :
    ∃ u v, Pass F u v (.right c d (r%(d+c))) ∧
    u+(r-front d c r)=x+(r+j-front d c (r+j)) ∧
    v+front d c r=y+front d c (r+j) := by
  induction j generalizing x y with
  | zero => exact ⟨_,_,f,rfl,rfl⟩
  | succ j ih =>
    rw [←Nat.add_assoc,←mstep] at f
    obtain ⟨u,v,w,hu,hv⟩ := ih (Pass.step f (.right hb (Nat.mod_lt (r+j) h)))
    have v := color_step h (r+j)
    refine ⟨_,_,w,?_⟩
    rw [←Nat.add_assoc]
    simp only [red,blue,decide_eq_true_eq] at hu hv v
    split at hu <;> split at hv <;> split at v <;> omega

theorem tail (h : r<d+c) (hb : (c,d)∈F.B)
    (f : Pass F x y (.right c d 0)) :
    Pass F (x+(c-(r-front d c r))) (y+(d-front d c r)) (.right c d r) := by
  have b : 0<d+c := by omega
  have g : r+(d+c-r)=d+c := by omega
  obtain ⟨u,v,w,hu,hv⟩ := go_right b hb r (d+c-r) (by rw [g,Nat.mod_self];exact f)
  rw [g, show front d c (d+c)=d by simp [front,Nat.div_self b]] at hu hv
  rw [Nat.mod_eq_of_lt h] at w
  have := small_suffix h
  rw [show x+(c-(r-front d c r))=u by omega,show y+(d-front d c r)=v by omega]
  exact w

theorem pass_of_not_dvd (F : Rig) (large : F.W*F.W≤t) (bad : ¬F.P∣t) :
    ∃ u, Pass F (F.x*t) (F.y*t) u := by
  have missed : ∃ p∈F.labels, ¬p∣t := by
    exact Classical.byContradiction (fun e => bad ((list_spec _ _).mpr
      fun p hp => Classical.byContradiction (fun h => e ⟨p,hp,h⟩)))
  obtain ⟨p,hp,b⟩ := missed
  obtain ⟨a,b',c,d,ha,hb,g⟩ := F.fuel p hp
  have := fits ha
  have := fits hb
  obtain ⟨i,j,r,hr,h,e1,e2⟩ := g.realize b (by unfold Rig.W;omega) large
  have travel := Pass.step (left_run g.U ha i)
    (.jump ha hb (Nat.mod_lt i g.U) (Nat.mod_lt j g.V) hp g h)
  have v := tail hr hb (right_run g.V hb j travel)
  rw [e1,e2]
  exact ⟨_,v⟩

end ILR.Joint.Direct
