import ILR.Bounds.FareyElect
namespace ILR.Joint.Previsit.Reset
open Free Spectrum
open Bridge (Slot red blue shade_len mstep lcmList list_spec list_pos slots slots_len
  front front_zero front_bound aligned_prefix residual color_step front_step)
open Direct (addR addL scaleR scaleL)
variable {a b c d i j k l n m x y r s t p q z h Y : Nat} {A B : Row} {L : List Nat}

variable {S P : List Nat} {u v : Nat × Nat} {K : Nat}


structure SafeStock (A B : Row) (S : List Nat) (x Y : Nat) : Prop where
  stock : Fast.Stock S Y
  six : S.length=6
  size : ∀q∈S, q≤80*Y
  hand : ∀q∈S, ¬q∣x
  left : ∀q∈S, ∀u∈A, ¬q∣u.1
  right : ∀q∈S, ∀v∈B, ¬q∣v.1

def deck (A : Row) (S : List Nat) (x y : Nat) := (x,y)::Fast.boost S A

theorem presentA : u∈deck A S x y ↔ u=(x,y) ∨ (∃p∈S,u=(p,1)) ∨ u∈A :=
  List.mem_cons.trans (or_congr_right Fast.boosted)

theorem readyQuick (g : ReadyRows A B x y Y) (s : SafeStock A B S x Y)
    (h : q∈S) : x<q*y ∧ 0<det q 1 x y := by
  have := g.ratio
  have := Nat.mul_lt_mul_of_pos_right (show Y<q by have := (s.stock.2 _ h).2;omega) g.blue
  simp only [det,Int.ofNat_one,Int.one_mul,←Int.ofNat_mul];omega

theorem deckClean (g : ReadyRows A B x y Y) (s : SafeStock A B S x Y) :
    Clean (deck A S x y) := by
  have neq {q} (m : q∈S) {u} (e : u∈A) : wedge (q,1) u ≠ 0 := by
    intro d
    rw [wedge,det,←Int.ofNat_mul,←Int.ofNat_mul] at d
    dsimp at d
    rw [Nat.one_mul] at d
    exact s.left q m _ e ⟨u.2,by omega⟩
  have h : Clean (Fast.boost S A) := by
    refine ⟨List.pairwise_append.mpr ⟨List.pairwise_map.mpr
      (List.Pairwise.imp (R:=fun a b => a≠b) (S:=fun a b : Nat => (a,1)≠(b,1)) (fun e eq => e (congrArg Prod.fst eq)) s.stock.1),g.ca.1,?_⟩,?_⟩
    · intro u m v e eq
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp m
      exact neq hq e (by rw [←eq];simp [wedge,det])
    intro u i v j f
    rcases Fast.boosted.mp i with ⟨p,a,rfl⟩|a <;>rcases Fast.boosted.mp j with ⟨q,b,rfl⟩|b
    · simp [wedge,det] at f; simp;omega
    · exact False.elim (neq a b f)
    · rw [wedge,flip_det] at f
      exact False.elim (neq b a (Int.neg_eq_zero.mp f))
    exact g.ca.2 _ a _ b f
  have ht {w} (m : w∈Fast.boost S A) : 0<wedge w (x,y) := by
    rcases Fast.boosted.mp m with ⟨q,f,rfl⟩|f
    · exact (readyQuick g s f).2
    exact g.side.1 _ f
  refine ⟨List.nodup_cons.mpr ⟨?_,h.1⟩,?_⟩
  · intro w;have := ht w; simp [wedge,det,Int.mul_comm] at this
  intro u i v j f
  rcases List.mem_cons.mp i with rfl|a <;>rcases List.mem_cons.mp j with rfl|b
  · rfl
  · have j := ht b
    rw [wedge,flip_det] at f
    exact False.elim ((Int.ne_of_gt j) (Int.neg_eq_zero.mp f))
  · exact False.elim ((Int.ne_of_gt (ht a)) f)
  exact h.2 _ a _ b f

theorem readyBlue (g : ReadyRows A B x y Y) (hv : v∈Fast.base B) :
    0<v.2 ∧ v.1+v.2≤Y*v.2 ∧ 0<det x y v.1 v.2 := by
  rcases Fast.based.mp hv with rfl|e
  · rw [Fast.det01]
    have := g.size
    exact ⟨by decide,by dsimp;omega,Int.ofNat_pos.mpr g.red⟩
  have h := (g.right _ e.1).2
  exact ⟨h.1,h.2.2,g.side.2 _ e.1⟩

theorem readyRed (g : ReadyRows A B x y Y) (s : SafeStock A B S x Y)
    (hu : u∈deck A S x y) : 0<u.1+u.2 ∧ (u=(x,y) ∨ 0<wedge u (x,y)) := by
  rcases presentA.mp hu with rfl|⟨q,f,rfl⟩|e
  · exact ⟨Nat.add_pos_left g.red _,.inl rfl⟩
  · exact ⟨Nat.succ_pos _,.inr (readyQuick g s f).2⟩
  exact ⟨(strict_length (g.side.1 _ e)).1,.inr (g.side.1 _ e)⟩

structure Put (A B : Row) (S P : List Nat) (x y Y p : Nat) (u v : Nat × Nat) (m : Nat) : Prop where
  origins : u∈deck A S x y ∧ v∈Fast.base B
  normal : p∈P → Tag u.1 u.2 v.1 v.2 Y p m ∧ 0<det u.1 u.2 x y ∧
    0<det x y v.1 v.2 ∧ ¬(p:Int)∣det x y v.1 v.2
  clock : p∈S → u=(p,1) ∧ v=(0,1) ∧ x<p*y ∧ ¬p∣x
  chooseA : ∀w∈deck A S x y, 0<wedge u w → ¬(p:Int)∣wedge w v
  chooseB : ∀w∈Fast.base B, 0<wedge w v → ¬(p:Int)∣wedge w v

theorem assign (g : ReadyRows A B x y Y) (s : SafeStock A B S x Y)
    (tags : ∀p∈P,Useful A B S x y Y p) (h : p∈Fast.merge S P) :
    ∃ u v m, Put A B S P x y Y p u v m := by
  rcases Fast.merged.mp h with quick|normal
  · refine ⟨(p,1),(0,1),1,⟨presentA.mpr (.inr (.inl ⟨_,quick,rfl⟩)),Fast.based.mpr (.inl rfl)⟩,
      fun z => False.elim ((tags _ z).outside quick),
      fun _ => ⟨rfl,rfl,(readyQuick g s quick).1,s.hand p quick⟩,?_,?_⟩
    · intro w mem e
      rw [wedge,Fast.det01,Int.ofNat_dvd]
      rcases presentA.mp mem with rfl|⟨q,f,rfl⟩|f
      · exact s.hand _ quick
      · intro d
        have le := (s.stock.2 _ quick).1.1
        have u : p=q := ((s.stock.2 _ f).1.2 _ d).resolve_left (by omega)
        simp [wedge,det,u] at e
      exact s.left _ quick _ f
    intro w mem e
    rw [wedge,Fast.det01,Int.ofNat_dvd]
    rw [wedge,Fast.det01] at e
    rcases Fast.based.mp mem with rfl|f
    · simp at e
    exact s.right _ quick _ f.1
  have h := tags _ normal
  obtain ⟨u,f,v,l,m,t,lo,hi⟩ := selectTag g h
  refine ⟨u,v,m,⟨presentA.mpr (.inr (.inr f)),Fast.based.mpr (.inr ⟨l,(g.right _ l).1⟩)⟩,
    fun _ => ⟨t,g.side.1 _ f,g.side.2 _ l,h.hand _ l⟩,
    fun w => False.elim (h.outside w),?_,?_⟩
  · intro w mem e
    rcases presentA.mp mem with rfl|⟨q,z,rfl⟩|z
    · exact h.hand _ l
    · exact h.quick _ z _ l
    exact lo _ z e
  intro w mem e
  rcases Fast.based.mp mem with rfl|z
  · rw [wedge,flip_det,Fast.det01] at e
    omega
  exact hi _ z.1 e

end ILR.Joint.Previsit.Reset
