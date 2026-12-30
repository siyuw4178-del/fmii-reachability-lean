import ILR.Bounds.PrevisitPick

namespace ILR.Joint.Previsit
open Free Spectrum
open Bridge (lcmList list_spec list_pos Fee Tiny absolute present square cube cubeRoot cube_spec
  heavy_light big_cost reduce_row absolute_bound overhead_power)
variable {a b c d i j k l n m x y r s t p q z h Y K : Nat} {A B C D : Row} {L S : List Nat}
  {u v : Nat × Nat}

def Cap (n K : Nat) := ∀ F : Rig, F.A.Nodup → F.B.Nodup → F.size=n → F.P≤K
def toll (n z : Nat) := Direct.extra n (8*z)

theorem allowance (n z : Nat) : 4*z ≤ toll n z := by
  unfold toll Direct.extra Direct.reserve
  have := Nat.le_mul_of_pos_left (2*(8*z)) (show 0<Direct.maskCount n*Direct.maskCount n+3 by omega)
  omega

theorem bound_gates (n : Nat) :
    (gates (Direct.Thin.gateCount n)).sum≤4*(Direct.maskCount n*Direct.maskCount n) := by
  have l : Direct.Thin.gateCount n+1≤2*Direct.maskCount n := by
    unfold Direct.Thin.gateCount Direct.maskCount;omega
  have u := Nat.mul_le_mul l (show Direct.Thin.gateCount n≤2*Direct.maskCount n by omega)
  rw [Nat.mul_mul_mul_comm] at u
  exact Nat.le_trans (cost_gates _) u

theorem clock_cost (hz : 0<z) (width : x+y≤4*z) (size : B.length≤2*z) :
    (2*B.length+z+8)+3+(1+(gates (Direct.Thin.gateCount n)).sum)*(x+y)≤toll n z := by
  have e := Nat.mul_le_mul (Nat.add_le_add_left (bound_gates n) 1) width
  rw [Nat.add_mul 1 (4*_),Nat.one_mul,Nat.mul_mul_mul_comm] at e
  unfold toll Direct.extra Direct.reserve
  rw [Nat.add_mul _ 3,Nat.mul_left_comm _ 2,Nat.mul_left_comm (Direct.maskCount n*_) 8]
  omega

theorem output (top : Cap n K) (ca : Clean A) (cb : Clean B) (t : Tiny B z)
    (h : ∀ v∈B,v.1<v.2) (g : Side x y A B) (fst : ∃ a b, (a,b)∈A)
    (hx : 0<x) (hy : 2≤y) (width : x+y≤4*z)
    (hj : n<cube (j+1)) (wide : square j≤z)
    (u : Direct.Thin.gateCount n≤z)
    (space : mass A+mass B+toll n z≤n)
    (nod : L.Nodup) (works : ∀ p∈L,z<p ∧ Prime p ∧ Works A B x y p) :
    lcmList L≤K := by
  have tuples : ∀ p, ∃ w : (Nat × Nat) × (Nat × Nat), p∈L → Pick A B x y p w.1 w.2 := by
    intro p
    by_cases e : p∈L
    · obtain ⟨a,b,f⟩ := (works p e).2.2
      exact ⟨(a,b),fun _ => f⟩
    exact ⟨((0,0),(0,0)),fun f => False.elim (e f)⟩
  let pair := fun p => Classical.choose (tuples p)
  have chosen : ∀ p∈L, Pick A B x y p (pair p).1 (pair p).2 :=
    fun p => Classical.choose_spec (tuples p)
  let G := gates (Direct.Thin.gateCount n)
  have ok : Independent (G++L) := independent nod
    (fun p e => ⟨(works p e).2.1,Nat.lt_of_le_of_lt u (works p e).1⟩)
  have sched : (mass A+mass B)*(mass A+mass B)*(mass A+mass B) ≤ lcmList G := by
    have f : mass A+mass B≤n := by omega
    have g : 4≤Direct.Thin.gateCount n := by unfold Direct.Thin.gateCount Direct.bits;omega
    rw [Nat.mul_assoc,show lcmList G=period (Direct.Thin.gateCount n) by exact period_gates g]
    exact Nat.le_trans (Nat.mul_le_mul f (Nat.mul_le_mul f f)) (Direct.Thin.exposure n)
  let bill := mass A+mass B+3+(1+G.sum)*(x+y)
  have h₁ := count cb.1 (show mass B≤n by omega) hj
  have h₂ : 2*B.length+z+8+bill≤n := by
    have m := clock_cost (n:=n) (B:=B) (by omega) width (by omega)
    unfold bill G;omega
  let F : Rig := ⟨A,B,x,y,hx,hy,g,fst,ca.2,L,G,fun _ h => (mem_gate.mp h).1,ok,
    (fun p => (pair p).1),(fun p => (pair p).2),
    fun p e => ⟨(chosen _ e).1,(chosen _ e).2.1,(chosen _ e).2.2.1⟩,
    fun p e => (chosen _ e).2.2.2,Or.inl sched,addr B,z,n-bill,
    fun v w => ⟨h _ w,t _ w,Nat.succ_pos _,at_most w cb.1⟩,
    fun _ e _ f => addr_order e f cb, fun _ e _ f => addr_unique e f cb,by omega⟩
  have eq : F.size=n := by
    change mass A+mass B+(n-bill)+3+(1+G.sum)*(x+y)=n
    unfold bill at *;omega
  exact top F ca.1 cb.1 eq

end ILR.Joint.Previsit
