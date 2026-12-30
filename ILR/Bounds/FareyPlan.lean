import ILR.Bounds.FareyGraph
/-! The upper interface for one pinned input.  A Plan fixes rows and
arithmetic witnesses only. It does not assume reachability, an LRI
lower bound, the transfer criterion, or a choice of global translation. -/
namespace ILR.Joint.Previsit.Reset
open Free Spectrum
open Bridge (Slot red blue shade_len mstep lcmList list_spec list_pos slots slots_len
  front front_zero front_bound aligned_prefix residual color_step front_step)
open Direct (addR addL scaleR scaleL)
variable {a b c d i j k l n m x y r s t p q z h Y : Nat} {A B : Row} {L : List Nat}


theorem no_fee (pr : Prime p) (lt : Y<p) : ¬p∣period Y := by
  induction Y with
  | zero =>
    rw [period]
    exact fun d => Nat.not_le_of_lt pr.1 (Nat.le_of_dvd (by decide) d)
  | succ Y ih =>
    rw [period]
    have div : Nat.lcm (period Y) (Y+1) ∣ period Y*(Y+1) :=
      Nat.lcm_dvd (Nat.dvd_mul_right _ _) (Nat.dvd_mul_left _ _)
    intro u
    have h := strip pr (ih (by omega)) (Nat.dvd_trans u div)
    exact Nat.not_le_of_lt lt (Nat.le_of_dvd (Nat.succ_pos _) h)

structure Plan where
  A : Row
  B : Row
  x : Nat
  y : Nat
  Y : Nat
  red : 0<x
  hand : (x,y)∈A
  live : ∃ a b, (a,b)∈A ∧ (a,b)≠(x,y)
  side : ∀ u∈A, ∀ v∈B, 0<det u.1 u.2 v.1 v.2
  ca : Clean A
  cb : Clean B
  left : ∀ u∈A, 0<u.1+u.2
  right : ∀ v∈B, 0<v.2
  L : Nat
  length : 0<L
  space : ∀ v∈B, 8*(v.1+v.2)≤L*v.2
  ordinary : List Nat
  quick : List Nat
  stock : Fast.Stock quick Y
  nd : ordinary.Nodup
  separate : ∀ p∈ordinary, p∉quick
  u : Nat → Nat × Nat
  v : Nat → Nat × Nat
  m : Nat → Nat
  origins : ∀ p∈Fast.merge quick ordinary, u p∈A ∧ v p∈B
  normal : ∀ p∈ordinary, Tag (u p).1 (u p).2 (v p).1 (v p).2 Y p (m p) ∧
    0<det (u p).1 (u p).2 x y ∧ 0<det x y (v p).1 (v p).2 ∧ ¬(p:Int)∣det x y (v p).1 (v p).2
  clock : ∀ q∈quick, u q=(q,1) ∧ v q=(0,1) ∧ x<q*y ∧ ¬q∣x
  height : (mass A+mass B)*(mass A+mass B)*(mass A+mass B) ≤ volume quick
  chooseA : ∀ p∈Fast.merge quick ordinary, ∀ w∈A, 0<det (u p).1 (u p).2 w.1 w.2 →
    ¬(p:Int)∣det w.1 w.2 (v p).1 (v p).2
  chooseB : ∀ p∈Fast.merge quick ordinary, ∀ w∈B, 0<det w.1 w.2 (v p).1 (v p).2 →
    ¬(p:Int)∣det w.1 w.2 (v p).1 (v p).2

namespace Plan
variable {F : Plan}
def labels (F : Plan) := Fast.merge F.quick F.ordinary
def width (F : Plan) (p : Nat) :=
  if p∈F.quick then 1 else holeWidth (F.v p).1 (F.v p).2 p (F.m p)
def D (F : Plan) (p : Nat) := det F.x F.y (F.v p).1 (F.v p).2
def shiftAt (F : Plan) (T p : Nat) := if p∈F.quick then 0 else F.D p*(T:Int)
def size (F : Plan) := mass F.A+mass F.B+F.L

theorem usable (F : Plan) :
    Independent F.labels ∧ ∀ p∈F.labels, Prime p ∧ ¬p∣period F.Y ∧ 0<F.width p ∧
      F.width p∣period F.Y := by
  refine ⟨Fast.together F.stock F.nd (fun p h => (F.normal _ h).1.prime),?_⟩
  intro p hp
  rcases Fast.merged.mp hp with quick|norm
  · obtain ⟨pr,z⟩ := F.stock.2 _ quick
    rw [width,if_pos quick]
    exact ⟨pr,no_fee pr (by omega),by decide,Nat.one_dvd _⟩
  have g := (F.normal _ norm).1
  rw [width,if_neg (F.separate _ norm)]
  exact ⟨g.prime,no_fee g.prime g.large,g.basic.2.1,period_dvd g.basic.2.1 g.basic.2.2.1⟩

theorem policy (F : Plan) (p : Nat) (hp : p∈F.labels) :
    Window (F.u p).1 (F.u p).2 (F.v p).1 (F.v p).2 F.x F.y F.Y p (F.width p) := by
  rcases Fast.merged.mp hp with q|o
  · obtain ⟨a,b,xp,_⟩ := F.clock _ q
    rw [width,if_pos q,a,b]
    exact fast_window (F.stock.2 _ q).1 xp F.red
  obtain ⟨tag,left,right,_⟩ := F.normal _ o
  rw [width,if_neg (F.separate _ o)]
  exact tag.window left right

theorem shield (F : Plan) :
    ∃ T, ∀ t, 0<t → t*period F.Y<lcmList F.ordinary → ∃ p∈F.labels,
      Ready (F.u p) (F.v p) F.x F.y F.Y p (F.width p) (F.shiftAt T p) t := by
  have spec (p : Nat) (hp : p∈F.ordinary) :
      F.width p∣period F.Y ∧ Prime p ∧ ¬(p:Int)∣F.D p := by
    have h := F.usable.2 p (Fast.merged.mpr (.inr hp))
    exact ⟨h.2.2.2,h.1,(F.normal _ hp).2.2.2⟩
  obtain ⟨T,_,z⟩ := choose_shift (period_pos _) spec
  refine ⟨T,?_⟩
  intro t pos short
  by_cases ok : ∀ p∈F.quick,p∣t
  · have hit : ∃ p∈F.ordinary, ¬Slit p (F.width p) (F.D p*((t:Int)-T)) := by
      apply Classical.byContradiction
      intro w
      exact Nat.not_le_of_lt short (z t pos (fun p h => Classical.byContradiction
        (fun e => w ⟨p,h,e⟩)))
    obtain ⟨p,hp,avoid⟩ := hit
    have incl : p∈F.labels := Fast.merged.mpr (.inr hp)
    have sz := Nat.le_trans F.height (Nat.le_of_dvd pos
      (all_divide F.stock.1 (fun p e => (F.stock.2 _ e).1) ok))
    have u := mass_ge (a:=(F.u p).1) (b:=(F.u p).2) (F.origins _ incl).1
    have v := mass_ge (a:=(F.v p).1) (b:=(F.v p).2) (F.origins _ incl).2
    refine ⟨p,incl,(F.policy p incl).complete ?_ (by omega) sz⟩
    rw [shiftAt,if_neg (F.separate _ hp)]
    rw [Int.mul_sub] at avoid
    exact avoid
  obtain ⟨p,hp,miss⟩ : ∃p∈F.quick,¬p∣t := Classical.byContradiction (fun w =>
    ok (fun p h => Classical.byContradiction (fun l => w ⟨p,h,l⟩)))
  obtain ⟨l,r,g,e⟩ := F.clock _ hp
  refine ⟨p,Fast.merged.mpr (.inl hp),?_⟩
  rw [width,shiftAt,if_pos hp,if_pos hp,l,r]
  exact fast pos g (F.stock.2 _ hp).1 e miss

theorem build (F : Plan) :
    ∃ G : Rig, G.A.Nodup ∧ G.B.Nodup ∧ G.size=F.size ∧ G.P=lcmList F.ordinary ∧
      G.J=period F.Y := by
  obtain ⟨T,cover⟩ := F.shield
  have ok := F.usable
  let G : Rig := ⟨F.A,F.B,F.x,F.y,F.Y,F.hand,F.live,F.side,F.ca.2,F.cb.2,F.left,F.right,
    F.L,F.length,F.space,F.labels,ok.1,F.u,F.v,F.width,F.shiftAt T,period F.Y,
    lcmList F.ordinary,period_pos _,ok.2,fun p h => ⟨(F.origins _ h).1,(F.origins _ h).2,
      F.policy p h⟩,F.chooseA,F.chooseB,cover⟩
  exact ⟨G,F.ca.1,F.cb.1,rfl,rfl,rfl⟩

theorem graph (F : Plan) :
    ∃ G : Graph F.size, ∃ w : Fin F.size, ∃ U : Inputs F.size 1,
      (U 0).red=single w ∧ (U 0).blue=empty ∧ LocallyReachable G U ∧
      ∀ t, IsReachableIn G U t → lcmList F.ordinary ≤ t*period F.Y := by
  obtain ⟨R,h,j,e,p,q⟩ := F.build
  rw [←e,←R.book_size]
  obtain ⟨x,y,z,b⟩ := R.graph_bounds h j
  rw [←p,←q]
  exact ⟨R.net,R.root,R.ports,x,y,z,b⟩

end Plan
end ILR.Joint.Previsit.Reset
