import ILR.Bounds.FareyFast

/-! A single input, one red address chain, no auxiliary pulse states.
The hand is included in A but is never the origin of a bridge. -/
namespace ILR.Joint.Previsit.Reset
open Free Spectrum
open Bridge (Slot red blue shade_len mstep lcmList list_spec list_pos slots slots_len
  front front_zero front_bound aligned_prefix residual color_step front_step)
open Direct (addR addL scaleR scaleL)
variable {a b c d i j k l n m x y r s t p q z h Y : Nat} {A B : Row} {L : List Nat}

theorem rev_delta (h : 0<d) (i : Nat) :
    rev c d Y (i+1)-rev c d Y i = rev c d Y (i%(c+d)+1)-rev c d Y (i%(c+d)) := by
  have f := (rev_res (Y:=Y) (c:=c) h i).1
  have g := Nat.mod_add_div i (c+d)
  rw [show i+1=i%(c+d)+1+(c+d)*(i/(c+d)) by omega,rev_shift (Y:=Y) (c:=c) h,f]
  omega

theorem red_delta (h : 0<d) (i : Nat) :
    rev c d Y (i+1)=rev c d Y i + (rev c d Y (i%(c+d)+1)-rev c d Y (i%(c+d))) ∧
    rev c d Y (i%(c+d)+1)-rev c d Y (i%(c+d))≤1 := by
  have g := rev_step (Y:=Y) (c:=c) h i
  have := rev_delta (Y:=Y) (c:=c) h i
  omega


structure Rig where
  A : Row
  B : Row
  x : Nat
  y : Nat
  Y : Nat
  hand : (x,y)∈A
  live : ∃ a b, (a,b)∈A ∧ (a,b)≠(x,y)
  side : ∀ u∈A, ∀ v∈B, 0<det u.1 u.2 v.1 v.2
  sepA : ∀ u∈A, ∀ v∈A, det u.1 u.2 v.1 v.2=0 → u=v
  sepB : ∀ u∈B, ∀ v∈B, det u.1 u.2 v.1 v.2=0 → u=v
  left : ∀ u∈A, 0<u.1+u.2
  right : ∀ v∈B, 0<v.2
  L : Nat
  length : 0<L
  space : ∀ v∈B, 8*(v.1+v.2)≤L*v.2
  labels : List Nat
  valid : Independent labels
  u : Nat → Nat × Nat
  v : Nat → Nat × Nat
  width : Nat → Nat
  H : Nat → Int
  J : Nat
  P : Nat
  jp : 0<J
  scale : ∀ p∈labels, Prime p ∧ ¬p∣J ∧ 0<width p ∧ width p∣J
  fuel : ∀ p∈labels, u p ∈ A ∧ v p ∈ B ∧
    Window (u p).1 (u p).2 (v p).1 (v p).2 x y Y p (width p)
  chooseA : ∀ p∈labels, ∀ w∈A, 0<det (u p).1 (u p).2 w.1 w.2 →
    ¬(p:Int)∣det w.1 w.2 (v p).1 (v p).2
  chooseB : ∀ p∈labels, ∀ w∈B, 0<det w.1 w.2 (v p).1 (v p).2 →
    ¬(p:Int)∣det w.1 w.2 (v p).1 (v p).2
  cover : ∀ t, 0<t → t*J<P → ∃ p∈labels, Ready (u p) (v p) x y Y p (width p) (H p) t

inductive Node where
  | chain (t : Nat)
  | left (a b i : Nat)
  | right (c d j : Nat)
deriving DecidableEq

namespace Rig
variable {F : Rig} {u v : Node}
def M (F : Rig) := F.x+F.y
def W (F : Rig) := mass F.A+mass F.B
theorem Mpos (F : Rig) : 0<F.M := F.left _ F.hand
theorem lpos (h : (a,b)∈F.A) : 0<a+b := F.left _ h
theorem dpos (h : (c,d)∈F.B) : 0<d := F.right _ h
theorem vpos (h : (c,d)∈F.B) : 0<c+d := by have := dpos h;omega

inductive Move (F : Rig) : Node → Nat → Node → Prop where
  | chain {i} : i<F.L → Move F (.chain i) 1 (.chain (i+1))
  | addr {c d} : (c,d)∈F.B → Move F (.chain 1) 0 (.right c d 0)
  | start {a b} : (a,b)∈F.A → Move F (.chain F.L) 1 (.left a b 0)
  | spin {a b i} : (a,b)∈F.A → i<a+b →
       Move F (.left a b i) (red (decide (i<a))) (.left a b ((i+1)%(a+b)))
  | bridge {a b c d i j p} : p∈F.labels → F.u p=(a,b) → F.v p=(c,d) →
       i<a+b → j<c+d → Guard a b c d F.Y p (F.width p) (F.H p) i j → Safe a b c d F.Y i j →
       Move F (.left a b i) 0 (.right c d j)
  | right {c d j} : (c,d)∈F.B → j<c+d →
       Move F (.right c d ((j+1)%(c+d))) (rev c d F.Y (j+1)-rev c d F.Y j) (.right c d j)

inductive Run (F : Rig) : Nat → Nat → Node → Prop where
  | start : Run F 0 0 (.chain 0)
  | step {u v i t r} : Run F t r u → Move F u i v → Run F (t+1) (r+i) v

theorem Move.unit (g : F.Move u i v) : i≤1 := by
  cases g with
  | @right c d j h e =>
    have := rev_step (c:=c) (Y:=F.Y) (dpos h) j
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


theorem left_run (h : (a,b)∈F.A) (i : Nat) :
    F.Run (F.L+1+i) (F.L+1+front a b i) (.left a b (i%(a+b))) := by
  induction i with
  | zero =>
    rw [front_zero,Nat.zero_mod]
    have lh := Run.step (Run.chain (Nat.le_refl _)) (.start h)
    exact lh
  | succ i ih =>
    have g := Run.step ih (.spin h (Nat.mod_lt _ (lpos h)))
    rw [mstep,Nat.add_assoc (F.L+1) (front a b i),←(color_step (lpos h) i).1] at g
    exact g

theorem right_run (w : (c,d)∈F.B) (r h : Nat)
    (f : F.Run t x (.right c d ((h+r)%(c+d)))) :
    ∃ y, F.Run (t+h) y (.right c d (r%(c+d))) ∧ y+rev c d F.Y r=x+rev c d F.Y (h+r) := by
  induction h generalizing t x with
  | zero => rw [Nat.zero_add] at f ⊢;exact ⟨x,f,rfl⟩
  | succ h ih =>
    rw [show h+1+r=h+r+1 by omega,←mstep] at f
    obtain ⟨y,m,l⟩ := ih (Run.step f (.right w (Nat.mod_lt _ (vpos w))))
    have e := (red_delta (c:=c) (Y:=F.Y) (dpos w) (h+r)).1
    rw [show h+1+r=h+r+1 by omega,show t+(h+1)=t+1+h by omega]
    exact ⟨y,m,by omega⟩


theorem dispatch (hp : p∈F.labels) (ok : Ready (F.u p) (F.v p) F.x F.y F.Y p (F.width p) (F.H p) t) :
    ∃ c d j, F.Run (F.L+1+F.M*t) (F.L+1+F.x*t) (.right c d j) := by
  obtain ⟨u,v,b⟩ := F.fuel p hp
  obtain ⟨i,k,j,path,guard,safe⟩ := ok
  have s := Run.step (left_run (a:=(F.u p).1) (b:=(F.u p).2) u i)
      (.bridge hp rfl rfl (Nat.mod_lt _ b.U) (Nat.mod_lt _ b.V) guard safe)
  obtain ⟨r,z,ef⟩ := right_run (c:=(F.v p).1) (d:=(F.v p).2) v j k s
  have ct := (b.exclude path guard safe).1
  obtain ⟨small,f,_⟩ := path
  rw [Nat.mod_eq_of_lt small] at z
  unfold M
  rw [Nat.add_mul]
  refine ⟨(F.v p).1,(F.v p).2,j,?_⟩
  rw [show F.L+1+(F.x*t+F.y*t)=F.L+1+i+1+k by omega,
      show F.L+1+F.x*t=r by omega]
  exact z


end Rig
end ILR.Joint.Previsit.Reset
