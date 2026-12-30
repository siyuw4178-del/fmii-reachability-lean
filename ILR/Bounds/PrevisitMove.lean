import ILR.Bounds.PrevisitCompare

namespace ILR.Joint.Previsit
open Free Spectrum
open Bridge (Slot red blue shade_len mstep lcmList list_spec list_pos slots slots_len
  front front_zero front_bound aligned_prefix residual color_step front_step)
open Direct (addR addL scaleR scaleL)
variable {a b c d i j k l n m x y r s t p q z h : Nat} {A B : Row} {L : List Nat}

inductive Node where
  | chain (t : Nat)
  | R
  | B
  | dead
  | pulse (q b t : Nat)
  | left (a b i : Nat)
  | right (c d j : Nat)
deriving DecidableEq

namespace Rig
variable {F : Rig} {u v : Node}
def phase (F : Rig) (q t : Nat) := Node.pulse q ((t/F.M)%q) (t%F.M)
def leave (F : Rig) (q t : Nat) := (t+1)%F.M=0 ∧ ((t+1)/F.M)%q≠0

/-- An edge uses one unit of total time; its label is the red increment. -/
inductive Move (F : Rig) : Node → Nat → Node → Prop where
  | chain {i} : i<F.L → Move F (.chain i) 1 (.chain (i+1))
  | addr {c d} : (c,d)∈F.B → Move F (.chain (2*F.addr c d)) 0 (.right c d 0)
  | partR : Move F (.chain F.L) 1 .R
  | partB : Move F (.chain F.L) 0 .B
  | terminal : Move F .R 0 .dead
  | hand : Move F .R 1 (F.phase 1 0)
  | gate {q} : q∈F.gates → Move F .B 0 (F.phase q 0)
  | pulse {q t r} : q∈F.slotsQ → F.clock q t + r = F.clock q (t+1) →
       Move F (F.phase q t) r (F.phase q (t+1))
  | block {q t} : q∈F.gates → F.leave q t → Move F (F.phase q t) 1 .dead
  | start {a b} : (a,b)∈F.A → Move F .R 1 (.left a b 0)
  | spin {a b i} : (a,b)∈F.A → i<a+b →
       Move F (.left a b i) (red (decide (i<a))) (.left a b ((i+1)%(a+b)))
  | bridge {a b c d i j p} : p∈F.labels → F.u p=(a,b) → F.v p=(c,d) →
       i<a+b → j<c+d → Guard a b c d p i j → Safe a b c d i j →
       Move F (.left a b i) 0 (.right c d j)
  | right {c d j} : (c,d)∈F.B → j<c+d →
       Move F (.right c d ((j+1)%(c+d))) (rev c d (j+1)-rev c d j) (.right c d j)

inductive Run (F : Rig) : Nat → Nat → Node → Prop where
  | start : Run F 0 0 (.chain 0)
  | step {u v i t r} : Run F t r u → Move F u i v → Run F (t+1) (r+i) v

theorem Move.unit (g : F.Move u i v) : i≤1 := by
  cases g with
  | @pulse q t r z e =>
    have := clock_step z t
    omega
  | @right c d j h e =>
    have := rev_step (vpos h) j
    omega
  | spin _ _ => unfold red; split <;> omega
  | _ => decide

theorem Run.bound (f : F.Run t r u) : r≤t := by
  induction f with
  | start => exact Nat.le_refl _
  | step _ g _ => have := g.unit;omega

theorem Run.chain (s : i≤F.L) : F.Run i i (.chain i) := by
  induction i with
  | zero => exact .start
  | succ i ih => exact .step (ih (by omega)) (.chain s)

theorem partR (F : Rig) : F.Run (F.L+1) (F.L+1) .R :=
  Run.step (Run.chain (Nat.le_refl _)) .partR

theorem partB (F : Rig) : F.Run (F.L+1) F.L .B :=
  Run.step (Run.chain (Nat.le_refl _)) .partB

theorem pulse (z : q∈F.slotsQ) (k : Nat) :
    F.Run (F.L+2+k) (F.clock q k) (F.phase q k) := by
  induction k with
  | zero =>
    rw [zero]
    rcases List.mem_cons.mp z with rfl|h
    · have hh := Run.step F.partR .hand
      exact hh
    have := F.strong _ h
    rw [if_neg (show q≠1 by omega)]
    exact Run.step F.partB (.gate h)
  | succ k ih =>
    obtain ⟨h,_⟩ := clock_step z k
    have e : F.clock q k + (F.clock q (k+1)-F.clock q k)=F.clock q (k+1) := by omega
    have r := Run.step ih (.pulse z e)
    rw [e] at r
    exact r

theorem blocked (t0 : 0<t) (miss : ¬ F.Q ∣ t) :
    F.Run (F.L+2+F.M*t) (F.clock 1 (F.M*t)) .dead := by
  obtain ⟨q,v,g⟩ : ∃ q∈F.gates, ¬q∣t :=
    Classical.byContradiction (fun e => miss ((list_spec _ _).mpr
      fun q h => Classical.byContradiction (fun l => e ⟨q,h,l⟩)))
  let j := F.M*t-1
  have m := Nat.mul_pos F.Mpos t0
  have eq : j+1=F.M*t := by unfold j;omega
  have l : F.leave q j := by
    rw [leave,eq,Nat.mul_div_cancel_left _ F.Mpos,Nat.mul_mod_right]
    exact ⟨rfl,fun e => g (Nat.dvd_iff_mod_eq_zero.mpr e)⟩
  have w := Run.step (pulse (F:=F) (q:=q) (List.mem_cons.mpr (.inr v)) j) (.block v l)
  rw [exit v l.1 l.2,Nat.add_assoc (F.L+2),eq] at w
  exact w

theorem left_run (h : (a,b)∈F.A) (i : Nat) :
    F.Run (F.L+2+i) (F.L+2+front a b i) (.left a b (i%(a+b))) := by
  induction i with
  | zero =>
    rw [front_zero,Nat.zero_mod]
    have lh := Run.step F.partR (.start h)
    exact lh
  | succ i ih =>
    have g := Run.step ih (.spin h (Nat.mod_lt _ (lpos h)))
    rw [mstep,Nat.add_assoc (F.L+2) (front a b i),←(color_step (lpos h) i).1] at g
    exact g

theorem right_run (w : (c,d)∈F.B) (r h : Nat)
    (f : F.Run t x (.right c d ((h+r)%(c+d)))) :
    ∃ y, F.Run (t+h) y (.right c d (r%(c+d))) ∧ y+rev c d r=x+rev c d (h+r) := by
  induction h generalizing t x with
  | zero => rw [Nat.zero_add] at f ⊢;exact ⟨x,f,rfl⟩
  | succ h ih =>
    rw [show h+1+r=h+r+1 by omega,←mstep] at f
    obtain ⟨y,m,l⟩ := ih (Run.step f (.right w (Nat.mod_lt _ (vpos w))))
    have e := (red_delta (vpos w) (h+r)).1
    rw [show h+1+r=h+r+1 by omega,show t+(h+1)=t+1+h by omega]
    exact ⟨y,m,by omega⟩

theorem early_run (w : (c,d)∈F.B) (i0 : i<c+d) :
    ∃ t r, t≤2*F.B.length+F.Z ∧ F.Run t r (.right c d i) := by
  obtain ⟨_,b,h,q⟩ := low w
  have l := F.space
  have pos := vpos w
  let T := 2*F.B.length-2*F.addr c d
  let Δ := (T+i)%(c+d)
  let h := T+(if Δ=0 then 0 else c+d-Δ)
  have f : (h+i)%(c+d)=0 := by
    unfold h
    by_cases e : Δ=0
    · rw [if_pos e,Nat.add_zero];exact e
    rw [if_neg e,show T+(c+d-Δ)+i=T+i+(c+d-Δ) by omega,Nat.add_mod]
    rw [Nat.mod_eq_of_lt (show c+d-Δ<c+d by omega)]
    exact (show (Δ+(c+d-Δ))%(c+d)=0 by
      have v := Nat.mod_lt (T+i) pos
      rw [show Δ+(c+d-Δ)=c+d by unfold Δ;omega,Nat.mod_self])
  have s := Run.step (Run.chain (F:=F) (show 2*F.addr c d≤F.L by omega)) (.addr w)
  obtain ⟨y,g,_⟩ := right_run (t:=2*F.addr c d+1) (x:=2*F.addr c d) w i h (by rw [f];exact s)
  rw [Nat.mod_eq_of_lt i0] at g
  refine ⟨_,y,?_,g⟩
  unfold h T
  split <;> omega

theorem dispatch (hp : p∈F.labels) (ok : Ready (F.u p) (F.v p) F.x F.y p t) :
    ∃ c d j, F.Run (F.L+2+F.M*t) (F.clock 1 (F.M*t)) (.right c d j) := by
  obtain ⟨u,v,b⟩ := F.fuel p hp
  obtain ⟨i,k,j,path,guard,safe⟩ := ok
  have s := Run.step (left_run (a:=(F.u p).1) (b:=(F.u p).2) u i)
      (.bridge hp rfl rfl (Nat.mod_lt _ b.U) (Nat.mod_lt _ b.V) guard safe)
  obtain ⟨r,z,ef⟩ := right_run (c:=(F.v p).1) (d:=(F.v p).2) v j k s
  have ct := (b.exclude path guard safe).1
  obtain ⟨small,f,_⟩ := path
  rw [Nat.mod_eq_of_lt small] at z
  rw [hand,show F.R (F.M*t)=F.x*t by
    simpa [M,R,front_zero] using front_shift F.Mpos 0 t]
  unfold M
  rw [Nat.add_mul]
  refine ⟨(F.v p).1,(F.v p).2,j,?_⟩
  rw [show F.L+2+(F.x*t+F.y*t)=F.L+2+i+1+k by omega,
      show F.L+F.x*t+2=r by omega]
  exact z

theorem collision (g : F.W*F.W*F.W≤t) (e : ¬F.P∣t) :
    ∃ c d j, F.Run (F.L+2+F.M*t) (F.clock 1 (F.M*t)) (.right c d j) := by
  obtain ⟨p,hp,m⟩ : ∃ p∈F.labels, ¬p∣t :=
    Classical.byContradiction (fun w => e ((list_spec _ _).mpr
      fun p h => Classical.byContradiction (fun l => w ⟨p,h,l⟩)))
  obtain ⟨u,v,b⟩ := F.fuel p hp
  have big : (F.u p).1+(F.u p).2+(F.v p).1+(F.v p).2≤F.W := by
    have f := Tail.fits (a:=(F.u p).1) (b:=(F.u p).2) u
    have d := Tail.fits (a:=(F.v p).1) (b:=(F.v p).2) v
    unfold W;omega
  obtain ⟨i,k,j,path,guard,safe⟩ := b.complete m big g
  exact dispatch hp (b.complete m big g)

end Rig
end ILR.Joint.Previsit
