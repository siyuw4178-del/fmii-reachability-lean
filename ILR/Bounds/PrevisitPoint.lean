import ILR.Bounds.PrevisitSound

namespace ILR.Joint.Previsit
open Free Spectrum
open Bridge (Slot red blue shade_len mstep lcmList list_spec list_pos slots slots_len
  front front_zero front_bound aligned_prefix residual color_step front_step)
open Direct (addR addL scaleR scaleL)
variable {a b c d i j k l n m x y r s t p q z h : Nat} {A B : Row} {L : List Nat}

namespace Rig
variable {F : Rig} {u v : Node}
def Alone (F : Rig) (t r : Nat) (u : Node) := F.Run t r u ∧ ∀ v, F.Run t r v → v=u
def Addressed (F : Rig) (u : Node) := ∃ t r, 0<t ∧ F.Alone t r u

theorem chain_alone (i0 : 0<i) (i1 : i≤F.L) : F.Addressed (.chain i) := by
  refine ⟨i,i,i0,Run.chain i1,?_⟩
  intro v e
  have g := e.sound
  cases v with
  | chain k => obtain ⟨_,rfl,_⟩ := g;rfl
  | R | B => have := g.1;omega
  | dead => rcases g with ⟨l,_⟩ | ⟨_,l,_⟩ <;> omega
  | pulse | left => obtain ⟨_,_,l,_⟩ := g;omega
  | right =>
    obtain ⟨f,_,early|⟨_,_,_,_,_,l,_⟩⟩ := right_split e
    · have := early_few early f;omega
    omega

theorem right_alone (w : (c,d)∈F.B) (j0 : j<c+d) :
    F.Addressed (.right c d j) := by
  obtain ⟨t,r,u,e⟩ := early_run w j0
  have f := F.space
  obtain ⟨_,_,early|⟨_,_,_,_,_,l,_⟩⟩ := right_split e
  · have q := early_few early w
    refine ⟨t,r,by omega,e,?_⟩
    intro v p
    have g := p.sound
    cases v with
    | chain k => obtain ⟨_,h,z⟩ := g;omega
    | R | B => have := g.1;omega
    | dead => rcases g with ⟨l,_⟩ | ⟨_,l,_⟩ <;> omega
    | pulse | left => obtain ⟨_,_,l,_⟩ := g;omega
    | right =>
      obtain ⟨w',_,e'|⟨_,_,_,_,_,l,_⟩⟩ := right_split p
      · obtain ⟨a,b⟩ := early_unique early w e' w'
        cases a;cases b;rfl
      omega
  omega

theorem fork_alone (F : Rig) :
    F.Addressed .R ∧ F.Addressed .B ∧ F.Addressed .dead := by
  have space := F.space
  have h (r : Nat) (a : F.L≤r) (v : Node) (s : F.Run (F.L+1) r v) :
      (v=.R ∧ r=F.L+1) ∨ (v=.B ∧ r=F.L) := by
    have z := s.sound
    cases v with
    | chain k => obtain ⟨m,h,_⟩ := z;omega
    | R => exact .inl ⟨rfl,z.2⟩
    | B => exact .inr ⟨rfl,z.2⟩
    | dead => rcases z with ⟨l,_⟩ | ⟨_,l,_⟩ <;> omega
    | pulse | left => obtain ⟨_,_,l,_⟩ := z;omega
    | right =>
      obtain ⟨w,_,e|⟨_,_,_,_,_,l,_⟩⟩ := right_split s
      · have := early_few e w;omega
      omega
  constructor
  · refine ⟨_,_,by omega,F.partR,?_⟩
    intro v e
    rcases h _ (by omega) v e with ⟨z,_⟩|⟨_,z⟩
    · exact z
    omega
  constructor
  · refine ⟨_,_,by omega,F.partB,?_⟩
    intro v e
    rcases h _ (by omega) v e with ⟨_,z⟩|⟨z,_⟩
    · omega
    exact z
  have dead := Run.step F.partR .terminal
  refine ⟨F.L+2,F.L+1,by omega,dead,?_⟩
  intro v e
  have g := e.sound
  cases v with
  | chain k => obtain ⟨m,h,_⟩ := g;omega
  | R | B => have := g.1;omega
  | dead => rfl
  | pulse =>
    obtain ⟨_,k,l,x,_⟩ := g
    rw [show k=0 by omega,zero] at x
    split at x <;> omega
  | left => obtain ⟨_,_,_,y,_⟩ := g;omega
  | right =>
    obtain ⟨w,_,s|⟨_,_,_,_,_,_,y,_⟩⟩ := right_split e
    · have := early_few s w;omega
    omega

/-- All possible late competitors, expressed in elapsed time and absolute red count. -/
theorem late_cases (k0 : 0<k) (e : F.Run (F.L+2+k) r v) :
    (v=.dead ∧ r=F.clock 1 k ∧ k%F.M=0 ∧ ¬F.Q∣k/F.M) ∨
    (∃ q, q∈F.slotsQ ∧ v=F.phase q k ∧ r=F.clock q k) ∨
    (∃ a b, (a,b)∈F.A ∧ v=.left a b (k%(a+b)) ∧ r=F.L+2+front a b k) ∨
    r<F.L+F.R k ∨
    ∃ p l, p∈F.labels ∧ r=F.L+2+l ∧ l<front (F.u p).1 (F.u p).2 k ∧
      ¬ (p:Int) ∣ det l (k-l) (F.v p).1 (F.v p).2 := by
  have g := e.sound
  cases v with
  | chain k => obtain ⟨m,h,_⟩ := g;omega
  | R | B => have := g.1;omega
  | dead =>
    rcases g with ⟨l,_⟩|⟨i,l,h⟩
    · omega
    rw [show i=k by omega] at h
    exact .inl ⟨rfl,h⟩
  | pulse q i j =>
    obtain ⟨u,a,l,t,x,y⟩ := g
    rw [show a=k by omega] at t x y
    exact .inr (.inl ⟨q,u,by rw [x,y];rfl,t⟩)
  | left a b j =>
    obtain ⟨u,l,z,t,x⟩ := g
    rw [show l=k by omega] at t x
    exact .inr (.inr (.inl ⟨a,b,u,by rw [x],t⟩))
  | right c d j =>
    right;right;right
    obtain ⟨w,_,s|⟨p,t,l,u,g,h,x,y,z⟩⟩ := right_split e
    · exact .inl (early_late s w (F.side.2 _ w))
    rw [show t=k by omega] at y z
    exact .inr ⟨p,l,u,x,y,by rw [g];exact z⟩

def goal := Node.pulse 1 0 0

theorem hand_goal (F : Rig) (t : Nat) : F.phase 1 (F.M*t)=goal := by
  simp [phase,goal,Nat.mod_one]

theorem goal_iff (F : Rig) (h : Nat) :
    F.Alone (F.L+2+F.M*h) (F.clock 1 (F.M*h)) goal ↔
      0<h ∧ F.P∣h ∧ F.Q∣h := by
  have hand0 : 1∈F.slotsQ := List.mem_cons_self
  constructor
  · rintro ⟨_,all⟩
    have k : 0<h := by
      by_cases k : h=0
      · subst h
        obtain ⟨a,b,w⟩ := F.live
        rw [Nat.mul_zero,hand,R,front_zero] at all
        have l := left_run w 0
        rw [front_zero] at l
        have g := all _ l
        cases g
      omega
    have gate : F.Q∣h := Classical.byContradiction (fun bad => by
      have e := all _ (blocked k bad)
      cases e)
    exact ⟨k,Classical.byContradiction (fun bad => by
      have hit : ∃ c d j, F.Run (F.L+2+F.M*h) (F.clock 1 (F.M*h)) (.right c d j) := by
        rcases F.cover with large|early
        · exact collision (Nat.le_trans large (Nat.le_of_dvd k gate)) bad
        obtain ⟨p,a,g⟩ := early h k bad
        exact dispatch a g
      obtain ⟨c,d,j,w⟩ := hit;have e := all _ w;cases e),gate⟩
  rintro ⟨h0,pd,qd⟩
  refine ⟨by rw [←hand_goal F h];exact pulse hand0 _,?_⟩
  intro v s
  rcases late_cases (Nat.mul_pos F.Mpos h0) s with ⟨_,_,_,z⟩|⟨q,_,u,e⟩|⟨a,b,z,_,e⟩|e|⟨p,l,g,e,_,no⟩
  · rw [Nat.mul_div_cancel_left _ F.Mpos] at z
    exact False.elim (z qd)
  · have g := F.offset_bound q (F.M*h)
    rw [hand,clock] at e
    have : q=1 := g.2.mp (by omega)
    rw [u,this,hand_goal]
  · have g := smaller (h:=F.side.1 (a,b) z) h0
    rw [hand,R,M] at e
    change front F.x F.y ((F.x+F.y)*h)<front a b ((F.x+F.y)*h) at g
    omega
  · rw [hand] at e;omega
  rw [hand,show F.R (F.M*h)=F.x*h by
    simpa [M,R,front_zero] using front_shift F.Mpos 0 h] at e
  have w : p∣h := (list_spec _ _).mp pd _ g
  apply False.elim
  apply no
  rw [show l=F.x*h by omega,M,Nat.add_mul,Nat.add_sub_cancel_left,scaleL]
  exact Int.dvd_trans (Int.ofNat_dvd.mpr w) (Int.dvd_mul_left _ _)

end Rig
end ILR.Joint.Previsit
