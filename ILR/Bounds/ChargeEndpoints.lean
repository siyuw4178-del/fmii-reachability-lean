import ILR.Bounds.ChargePay
/-! Endpoints: exchanging colors is literal graph transport, and
small target points require no payment at all. -/
namespace ILR.Joint.Charge
open Free Reinvest Fusion
variable {a b c d i j k l m n p q r s t x y z h K Q D R L P : Nat}
  {U V U' V' X Y Z : List Nat} {A B C E M A' B' M' : Row} {G : Graph n} {u v w : Fin n} {S S' T : List (Fin n)}
open Bridge (square cube cut_floor cut_pos absolute absolute_bound largeRow big_cost row_charge)
open Kink.Thin (x_pos y_pos axis)
open Direct (bits mulbits powUp changePow doublePow)



def swapG (G : Graph n) : Graph n := ⟨G.blue,G.red⟩
def swapI (A : InputSupport n) : InputSupport n := ⟨A.blue,A.red⟩

theorem swap_walk {W : Support n} (g : Walk G W i j v) : Walk (swapG G) W j i v := by
  induction g with
  | start h => exact .start h
  | red _ e ih => exact .blue ih e
  | blue _ e ih => exact .red ih e

theorem change {F : InputSupport n} (g : InputWalk G F i j v) :
    InputWalk (swapG G) (swapI F) j i v := by
  cases g with
  | red h => exact .blue (swap_walk h)
  | blue h => exact .red (swap_walk h)

theorem orient_iff (F : InputSupport n) :
    InputWalk G F i j v ↔ InputWalk (swapG G) (swapI F) j i v :=
  ⟨change,fun e => change e⟩

theorem ceiling_pos (hn : 0<n) : 0<ceiling n := Nat.mul_pos hn (floor_pos hn)

theorem fund (hn : 0<n) (xy : x≤y) (hy : 2*D<y) (par : ParallelAt G D x y) :
    ∃P,P≤ceiling n ∧ EdgePaid G n D P x y := by
  have sc := all_scc G
  have cl : Closed G (List.finRange n) := fun _ _ _ _ => by simp [List.finRange]
  by_cases hx : 0<x
  · obtain ⟨A,B,M,X,Y,g⟩ := ledger sc par cl hx hy
    exact pay hn par hx xy g
  obtain ⟨A,B,M,g⟩ := Fusion.ledger sc par cl
  have e : B=[] := by
    by_cases t : B=[]
    · exact t
    obtain ⟨i,j,f⟩ := Bridge.present t
    have := x_pos (g.cut.2 _ f)
    omega
  have c := g.budget
  rw [List.length_finRange] at c
  obtain ⟨P,p,v,dv,ac,_,_⟩ := empty (G:=G) (D:=D) hn g.cut c g.small (.inr e)
  exact ⟨P,Nat.le_trans v (Nat.le_mul_of_pos_left _ hn),g.pays sc p dv ac⟩

theorem up (hn : 0<n) (xy : x≤y) (G : Graph n) :
    ∃ i j, i ≤ x ∧ j ≤ y ∧ i+j ≤ Free.cap n n (ceiling n) ∧
      ∀ (A : InputSupport n) (v : Fin n), InputWalk G A x y v ↔ InputWalk G A i j v := by
  have sc := all_scc G
  by_cases high : 2*barrier n n<y
  · by_cases ok : ParallelAt G (barrier n n) x y
    · obtain ⟨P,pq,md⟩ := fund hn xy high ok
      obtain ⟨i,j,xi,yj,h,sig⟩ := clip_point hn md.pos (barrier n n) x y
      have le := Nat.mul_le_mul_left (4*n) (Nat.add_le_add_left pq (barrier n n))
      refine ⟨i,j,xi,yj,Nat.le_trans h le,fun _ _ => ?_⟩
      by_cases eq : x=i ∧ y=j
      · rw [eq.1,eq.2]
      exact ⟨edge_move sc hn md sig eq,edge_move sc hn (md.move sc sig) sig.symm (by omega)⟩
    obtain ⟨i,j,xi,yj,h,sig⟩ := clip_point hn (ceiling_pos hn) (barrier n n) x y
    have eq := Classical.byContradiction fun diff => ok (parallel_at sc sig diff)
    exact ⟨i,j,xi,yj,h,by rw [eq.1,eq.2];simp⟩
  refine ⟨x,y,Nat.le_refl _,Nat.le_refl _,?_,by simp⟩
  have v := Nat.mul_le_mul_right (barrier n n+ceiling n) (show 4≤4*n by omega)
  unfold Free.cap;omega

theorem endpoints (hn : 0<n) (G : Graph n) (x y : Nat) :
    ∃ i j, i ≤ x ∧ j ≤ y ∧ i+j ≤ Free.cap n n (ceiling n) ∧
      ∀ (A : InputSupport n) (v : Fin n), InputWalk G A x y v ↔ InputWalk G A i j v := by
  rcases Nat.le_total x y with h|h
  · exact up hn h G
  obtain ⟨j,i,a,b,c,g⟩ := up hn h (swapG G)
  refine ⟨i,j,b,a,by omega,?_⟩
  intro A v
  exact (orient_iff A).trans ((g _ v).trans (orient_iff A).symm)

theorem compress (hn : 0<n) (G : Graph n) (A : InputSupport n) :
    Surgery.Compressible G A (Free.cap n n (ceiling n)) := by
  intro x y s big pt
  obtain ⟨i,j,le,ly,small,e⟩ := endpoints hn G x y
  have h := (e A s).mp (inputPoint_iff.mp pt).1
  refine ⟨i,j,le,ly,?_,by omega,h,fun v w => (e A v).mpr w⟩
  cases h <;> omega
end ILR.Joint.Charge
