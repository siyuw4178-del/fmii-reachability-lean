import ILR.Bounds.TailRows
namespace ILR.Joint.Tail.Thin
open Free
open Bridge (lcmList list_spec list_pos Fee Tiny absolute present square cube cubeRoot cube_spec
  heavy_light big_cost reduce_row absolute_bound overhead_power row_payment count_large largeRow)
open Direct (heavyFee toll wages costH bits mulbits)
open Direct.Thin (dirt gateCount free_up borders line exposure)
open Kink.Thin (normal_length unit normal x_pos y_pos axis)
variable {a b c d i j k l n m x y r s t p q z u v h K P Y F D : Nat} {A B C E : Row}


/-- Heavy products and tiny left partners are charged separately. -/
def Bad (Y U V : Nat) : Prop :=
  Y*Y ≤ 128*(U*V) ∨ U<32*(4*V/Y)

theorem step_width (hY : 128≤Y) (v0 : 0<v) (e : z*Y≤4*v) : 4*z<v := by
  have := Nat.mul_le_mul_left z hY
  rw [Nat.mul_comm z 128] at this
  omega

theorem c_ratio (eq : a*d=D+b*c) (less : D≤4*(d+c))
    (fit : b≤a) (big : 32≤a+b) : d≤3*c := by
  have h : 16≤a := by omega
  apply Nat.le_of_not_lt
  intro e
  have k := Nat.mul_le_mul_right c fit
  have f := Nat.mul_le_mul_left a (by omega : 3*c≤d)
  have g := Nat.mul_le_mul_right d h
  rw [Nat.mul_left_comm a] at f
  omega

theorem cost_ratio (eq : a*d=D+b*c) (more : Y<D)
    (less : D≤4*(d+c)) (u : 128*((a+b)*(d+c))<Y*Y)
    (e : z*Y≤4*(d+c)) (d0 : 0<d) :
    4*((z+3)*b*(d+c))<d*D := by
  have f : b*(d+c)≤(a+b)*d := by
    rw [Nat.mul_add,Nat.add_mul];omega
  have g : (z+3)*Y ≤ 16*(d+c) := by
    rw [Nat.add_mul];omega
  have h : 4*((z+3)*(a+b))<Y := by
    apply Nat.lt_of_mul_lt_mul_right (a:=Y)
    rw [Nat.mul_assoc,Nat.mul_assoc (z+3),Nat.mul_left_comm (z+3)]
    have k := Nat.mul_le_mul_left (a+b) g
    rw [Nat.mul_left_comm (a+b) 16] at k
    omega
  rw [Nat.mul_assoc (z+3),Nat.mul_comm d D]
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left (z+3) f))
  rw [←Nat.mul_assoc (z+3),←Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right (Nat.lt_trans h more) d0

theorem effective (hY : 128≤Y) (eq : det a b c d=(D:Int))
    (l : 0<det a b x y) (r : 0<det x y c d)
    (cp : 0<c) (bp : 0<b) (fit : b≤a) (prim : c.gcd d=1)
    (more : Y<D) (ok : ¬Bad Y (a+b) (d+c)) (fee : Covers Y F d c) :
    Tag Y F a b c d x y D := by
  have d0 := y_pos r
  have z := tip_cost Y d c
  have w := step_width hY (by omega : 0<d+c) z
  have dp : 0<D := by omega
  refine ⟨l,r,cp,d0,dp,eq,prim,by omega,w,fee,?_⟩
  by_cases far : 4*(d+c)<D
  · exact .inl far
  have y0 : 0<Y := by omega
  have ge : 1≤4*(d+c)/Y := (Nat.le_div_iff_mul_le y0).mpr (by omega)
  have u : 32*(4*(d+c)/Y)≤a+b := Nat.le_of_not_lt (fun p =>ok (.inr p))
  have f : a*d=D+b*c := by
    rw [det,←Int.ofNat_mul,←Int.ofNat_mul] at eq;omega
  have less := Nat.le_of_not_lt far
  have shape := c_ratio f less fit (by omega)
  have width := cost_ratio f more less (Nat.lt_of_not_ge (fun p =>ok (.inl p))) z d0
  refine .inr ⟨⟨eq,dp,?_,bp,width,prim,by omega,?_⟩,less,shape,y0⟩
  · rw [tip,if_pos shape];omega
  apply Nat.le_of_not_lt
  intro e
  rw [show d=1 by omega,Nat.one_mul] at width
  have q : 1≤(tip Y 1 c+3)*b := Nat.mul_pos (by omega) bp
  have := Nat.le_mul_of_pos_left (1+c) q
  omega

end ILR.Joint.Tail.Thin
