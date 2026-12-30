import ILR.Bounds.PrevisitHit

namespace ILR.Joint.Previsit
open Free Spectrum
open Bridge (Slot red blue shade_len mstep lcmList list_spec list_pos slots slots_len
  front front_zero front_bound aligned_prefix residual color_step front_step)
open Direct (addR addL scaleR scaleL)
variable {a b c d i j k l n m x y r s t p q z h : Nat} {A B : Row} {L : List Nat}

/-! A common input with earlier deterministic visits to the slow orbits.
    Modulus 1 denotes the hand.  All genuine gates have modulus ≥3. -/

structure Rig where
  A : Row
  B : Row
  x : Nat
  y : Nat
  pos : 0<x
  gap : 2≤y
  side : Side x y A B
  live : ∃ a b, (a,b)∈A
  sep : ∀ u∈A, ∀ v∈A, det u.1 u.2 v.1 v.2=0 → u=v
  labels : List Nat
  gates : List Nat
  strong : ∀ q∈gates, 3≤q
  valid : Independent (gates++labels)
  u : Nat → Nat × Nat
  v : Nat → Nat × Nat
  fuel : ∀ p∈labels, u p ∈ A ∧ v p ∈ B ∧
    Tag (u p).1 (u p).2 (v p).1 (v p).2 x y p
  choose : ∀ p∈labels, ∀ w∈A, 0<det (u p).1 (u p).2 w.1 w.2 →
    ¬(p:Int)∣det w.1 w.2 (v p).1 (v p).2
  cover : (mass A+mass B)*(mass A+mass B)*(mass A+mass B) ≤ lcmList gates ∨ Universal labels u v x y
  addr : Nat → Nat → Nat
  Z : Nat
  L : Nat
  right : ∀ w∈B, w.1<w.2 ∧ w.1+w.2≤Z ∧
    0<addr w.1 w.2 ∧ addr w.1 w.2≤B.length
  order : ∀ u∈B, ∀ v∈B, addr u.1 u.2 < addr v.1 v.2 →
    0 < det v.1 v.2 u.1 u.2
  unique : ∀ u∈B, ∀ v∈B, addr u.1 u.2 = addr v.1 v.2 → u=v
  space : 2*B.length+Z+8≤L

namespace Rig
variable {F : Rig}
def M (F : Rig) := F.x+F.y
def W (F : Rig) := mass F.A+mass F.B
def P (F : Rig) := lcmList F.labels
def Q (F : Rig) := lcmList F.gates
def R (F : Rig) (t : Nat) := front F.x F.y t
def slotsQ (F : Rig) := 1::F.gates
theorem Mpos (F : Rig) : 0<F.M := by have := F.pos;unfold M;omega
theorem qpos (h : q ∈ F.slotsQ) : 0<q := by
  rcases List.mem_cons.mp h with h|h
  · omega
  have := F.strong q h
  omega
theorem low (h : (c,d)∈F.B) : c<d ∧ c+d≤F.Z ∧
    0<F.addr c d ∧ F.addr c d≤F.B.length := F.right _ h
theorem lpos (h : (a,b)∈F.A) : 0<a+b := (strict_length (F.side.1 _ h)).1
theorem vpos (h : (c,d)∈F.B) : 0<c+d := (strict_length (F.side.2 _ h)).2
theorem length (F : Rig) : 0<F.L := by have := F.space;omega
theorem Ppos (F : Rig) : 0<F.P :=
  list_pos _ (fun _ h => Nat.lt_trans (by decide : 0<1) (F.valid.positive (List.mem_append.mpr (.inr h))))
theorem Qpos (F : Rig) : 0<F.Q := list_pos _ (fun _ h => by have := F.strong _ h;omega)

def gain (F : Rig) (q s t : Nat) : Nat :=
  if q=1 then 2 else
    if s=0 then (if F.x<t then 1 else 0) else
      if s+1=q then (if t=0 then 1 else 0) else 1
def offset (F : Rig) (q k : Nat) := F.gain q ((k/F.M)%q) (k%F.M)
def clock (F : Rig) (q k : Nat) := F.L+F.R k+F.offset q k

theorem offset_bound (F : Rig) (q k : Nat) :
    F.offset q k ≤ 2 ∧ (F.offset q k=2 ↔ q=1) := by
  dsimp only [offset,gain]
  repeat' split
  all_goals omega

theorem phase_div (h : t<F.M) (s : Nat) :
    (F.M*s+t)/F.M=s ∧ (F.M*s+t)%F.M=t := by
  rw [Nat.add_comm,Nat.add_mul_div_left _ _ F.Mpos,
    Nat.div_eq_of_lt h,Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]
  exact ⟨rfl,rfl⟩

theorem lap (h : t<F.M) (s : Nat) :
    F.R (F.M*s+t)=F.x*s+min F.x t := by
  change F.x*((F.M*s+t)/F.M)+min F.x ((F.M*s+t)%F.M)=_
  rw [(phase_div h s).1,(phase_div h s).2]

theorem clock_eq (h : t<F.M) (q s : Nat) :
    F.clock q (F.M*s+t)=F.L+(F.x*s+min F.x t)+F.gain q (s%q) t := by
  rw [clock,lap h,offset,(phase_div h s).1,(phase_div h s).2]

theorem zero (F : Rig) (q : Nat) : F.clock q 0 = F.L+(if q=1 then 2 else 0) := by
  simp [clock,R,front_zero,offset,gain]

theorem hand (F : Rig) (k : Nat) : F.clock 1 k=F.L+F.R k+2 := by
  simp [clock,offset,gain]

theorem phase_next (F : Rig) (k : Nat) :
    ((k+1)/F.M= k/F.M ∧ (k+1)%F.M=k%F.M+1 ∧ k%F.M+1<F.M) ∨
    ((k+1)/F.M= k/F.M+1 ∧ (k+1)%F.M=0 ∧ k%F.M+1=F.M) := by
  have f := Nat.mod_add_div k F.M
  have v := Nat.mod_lt k F.Mpos
  by_cases e : k%F.M+1<F.M
  · have g := phase_div e (k/F.M)
    rw [show F.M*(k/F.M)+(k%F.M+1)=k+1 by omega] at g
    exact .inl ⟨g.1,g.2,e⟩
  have g := phase_div F.Mpos (k/F.M+1)
  rw [Nat.mul_succ,show F.M*(k/F.M)+F.M+0=k+1 by omega] at g
  exact .inr ⟨g.1,g.2,by omega⟩

theorem phase_next_eq (h : i%F.M=j%F.M) (e : (i/F.M)%q=(j/F.M)%q) :
    (i+1)%F.M=(j+1)%F.M ∧ ((i+1)/F.M)%q=((j+1)/F.M)%q := by
  rcases F.phase_next i with ⟨a,b,c⟩|⟨a,b,c⟩ <;>
    rcases F.phase_next j with ⟨d,f,g⟩|⟨d,f,g⟩ <;> try omega
  · rw [a,d,b,f,h,e];exact ⟨rfl,rfl⟩
  rw [a,d,b,f,←mstep (i/F.M),←mstep (j/F.M),e];exact ⟨rfl,rfl⟩

theorem step_eq (h : i%F.M=j%F.M) (e : (i/F.M)%q=(j/F.M)%q)
    (g : F.clock q i + r = F.clock q (i+1)) :
    F.clock q j + r = F.clock q (j+1) := by
  have eq := phase_next_eq h e
  have s := (color_step F.Mpos i).1
  have t := (color_step F.Mpos j).1
  change F.R (i+1)=F.R i+red (decide (i%F.M<F.x)) at s
  change F.R (j+1)=F.R j+red (decide (j%F.M<F.x)) at t
  rw [h] at s
  unfold clock offset at g ⊢
  rw [e,h,eq.1,eq.2] at g
  omega

theorem clock_step (z : q∈F.slotsQ) (k : Nat) :
    F.clock q k≤F.clock q (k+1) ∧ F.clock q (k+1)≤F.clock q k+1 := by
  have s := (color_step F.Mpos k).1
  change F.R (k+1)=F.R k+red (decide (k%F.M<F.x)) at s
  have := F.pos
  have := F.gap
  have h := qpos z
  have g := Nat.mod_lt (k/F.M) h
  rcases F.phase_next k with ⟨a,b,c⟩|⟨a,b,c⟩
  · unfold clock offset
    rw [a,b,s]
    simp only [gain,red,decide_eq_true_eq,ite_true]
    repeat' split
    all_goals omega
  have e : F.x<k%F.M := by unfold M at *;omega
  unfold clock offset
  rw [a,b,s,←mstep]
  simp only [gain,red,decide_eq_true_eq,ite_true]
  by_cases l : (k/F.M)%q+1=q
  · rw [l,Nat.mod_self]
    repeat' split
    all_goals omega
  rw [Nat.mod_eq_of_lt (show (k/F.M)%q+1<q by omega)]
  repeat' split
  all_goals omega

end Rig
end ILR.Joint.Previsit
