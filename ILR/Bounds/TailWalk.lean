import ILR.Bounds.TailConstruct

namespace ILR.Joint.Tail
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
  Y : Nat
  tax : Nat
  tax_pos : 0<tax
  fuel : ∀ p∈labels, ∃ a b c d, (a,b)∈A ∧ (c,d)∈B ∧ Tag Y tax a b c d x y p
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
  have := g.size;omega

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
  | right {c d j} : (c,d)∈F.B → j<d+c → 0<d → 0<c →
      Turn F (.right c d ((j+1)%(d+c))) (edge F.Y d c j) (.right c d j)
  | jump {a b c d i j p} : (a,b)∈F.A → (c,d)∈F.B → i<a+b → j<d+c →
      p∈F.labels → Tag F.Y F.tax a b c d F.x F.y p → guard F.Y a b c d p i j →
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

theorem right_run (d0 : 0<d) (c0 : 0<c) (hb : (c,d)∈F.B) (j : Nat)
    (f : Pass F x y (.right c d (j%(d+c)))) :
    Pass F (x+(j-bent F.Y d c j)) (y+bent F.Y d c j) (.right c d 0) := by
  induction j generalizing x y with
  | zero => simpa [bent_zero] using f
  | succ j ih =>
    rw [← mstep] at f
    have e := ih (Pass.step f (.right hb (Nat.mod_lt j (by omega)) d0 c0))
    rw [(bent_turn d0 c0 F.Y j).1,(bent_turn d0 c0 F.Y j).2,Nat.add_comm (j-bent F.Y d c j),Nat.add_comm (bent F.Y d c j),←Nat.add_assoc,←Nat.add_assoc]
    exact e

theorem go_right (d0 : 0<d) (c0 : 0<c) (hb : (c,d)∈F.B) (r j : Nat)
    (f : Pass F x y (.right c d ((r+j)%(d+c)))) :
    ∃ u v, Pass F u v (.right c d (r%(d+c))) ∧
    u+(r-bent F.Y d c r)=x+(r+j-bent F.Y d c (r+j)) ∧
    v+bent F.Y d c r=y+bent F.Y d c (r+j) := by
  induction j generalizing x y with
  | zero => exact ⟨_,_,f,rfl,rfl⟩
  | succ j ih =>
    rw [←Nat.add_assoc,←mstep] at f
    obtain ⟨u,v,w,hu,hv⟩ := ih (Pass.step f (.right hb (Nat.mod_lt (r+j) (by omega)) d0 c0))
    have v := bent_turn d0 c0 F.Y (r+j)
    refine ⟨_,_,w,?_⟩
    rw [←Nat.add_assoc]
    omega

theorem tail (d0 : 0<d) (c0 : 0<c) (h : r<d+c) (hb : (c,d)∈F.B)
    (f : Pass F x y (.right c d 0)) :
    Pass F (x+(c-(r-bent F.Y d c r))) (y+(d-bent F.Y d c r)) (.right c d r) := by
  have b : 0<d+c := by omega
  have g : r+(d+c-r)=d+c := by omega
  obtain ⟨u,v,w,hu,hv⟩ := go_right d0 c0 hb r (d+c-r) (by rw [g,Nat.mod_self];exact f)
  rw [g, bent_end b F.Y] at hu hv
  rw [Nat.mod_eq_of_lt h] at w
  have := small_suffix h F.Y
  rw [show x+(c-(r-bent F.Y d c r))=u by omega,show y+(d-bent F.Y d c r)=v by omega]
  exact w

def Rig.toll (F : Rig) := lcmList (F.B.map (fun u => (det F.x F.y u.1 u.2).toNat))

theorem Rig.toll_pos (F : Rig) : 0<F.toll := by
  apply list_pos
  intro p h
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
  have := F.side.2 u hu
  omega

theorem pass_of_not_dvd (F : Rig) (large : F.W*F.W≤t) (bad : ¬F.P∣F.toll*t*F.tax) :
    ∃ u, Pass F (F.x*t) (F.y*t) u := by
  have missed : ∃ p∈F.labels, ¬p∣F.toll*t*F.tax := by
    exact Classical.byContradiction (fun e => bad ((list_spec _ _).mpr
      fun p hp => Classical.byContradiction (fun h => e ⟨p,hp,h⟩)))
  obtain ⟨p,hp,e⟩ := missed
  obtain ⟨a,b',c,d,ha,hb,g⟩ := F.fuel p hp
  have w : (det F.x F.y c d).toNat∣F.toll :=
    (list_spec _ _).mp (Nat.dvd_refl _) _ (List.mem_map.mpr ⟨_,hb,rfl⟩)
  have b : ¬p∣(det F.x F.y c d).toNat*t*F.tax :=
    fun h => e (Nat.dvd_trans h (Nat.mul_dvd_mul (Nat.mul_dvd_mul w (Nat.dvd_refl _)) (Nat.dvd_refl _)))
  have := fits ha
  have := fits hb
  obtain ⟨i,j,r,hr,h,e1,e2⟩ := g.realize b (by unfold Rig.W;omega) large
  have travel := Pass.step (left_run g.U ha i)
    (.jump ha hb (Nat.mod_lt i g.U) (Nat.mod_lt j g.V) hp g h)
  have v := tail g.blue_pos g.red_pos hr hb (right_run g.blue_pos g.red_pos hb j travel)
  rw [e1,e2]
  exact ⟨_,v⟩

end ILR.Joint.Tail
