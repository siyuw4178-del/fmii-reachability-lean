import ILR.Bounds.CutValue

namespace ILR.Joint.Free
variable {n t B P D x y i j a b c d e f g h r s k l : Nat} {α β : Int}
  {G : Graph n} {u v w z : Fin n} {S : List (Fin n)}

/-- Two frozen transverse forms determine the point exactly. -/
theorem pin (fx : form (-(b:Int)) a x y = form (-(b:Int)) a i j)
    (h : 0<form α β a b) (fy : form α β x y = form α β i j) :
    x=i ∧ y=j := by
  have hx : form α β a b * x =
      a * form α β x y - β * form (-(b:Int)) a x y := by
    simp only [form,Int.mul_add,Int.add_mul,Int.mul_neg,Int.neg_mul,Int.mul_comm,
      Int.mul_left_comm,Int.mul_assoc]
    omega
  have hy : form α β a b * y =
      b * form α β x y + α * form (-(b:Int)) a x y := by
    simp only [form,Int.mul_add,Int.add_mul,Int.mul_neg,Int.neg_mul,Int.mul_comm,
      Int.mul_left_comm,Int.mul_assoc]
    omega
  rw [fy,fx] at hx hy
  have ex : form α β a b * x = form α β a b * i := by
    rw [hx]
    simp only [form,Int.mul_add,Int.add_mul,Int.mul_neg,Int.neg_mul,Int.mul_comm,
      Int.mul_left_comm,Int.mul_assoc];omega
  have ey : form α β a b * y = form α β a b * j := by
    rw [hy]
    simp only [form,Int.mul_add,Int.add_mul,Int.mul_neg,Int.neg_mul,Int.mul_comm,
      Int.mul_left_comm,Int.mul_assoc];omega
  have := Int.eq_of_mul_eq_mul_left (show form α β a b≠0 by omega) ex
  have := Int.eq_of_mul_eq_mul_left (show form α β a b≠0 by omega) ey
  omega

theorem parallel (p : det a b e f = 0) :
    (e:Int)*(a+b) = a*((e:Int)+f) ∧ (f:Int)*(a+b) = b*((e:Int)+f) := by
  simp only [det,Int.mul_add,Int.add_mul,Int.mul_comm] at p ⊢;omega

theorem run (sig : Signature t (t*B) P x y i j)
    (line : form (-(b:Int)) a x y = form (-(b:Int)) a i j)
    (hu : 0<a+b) (col : det a b e f=0) (md : e+f ∣ P) :
    ∃ p : Int, (i:Int)-x=e*p ∧ (j:Int)-y=f*p := by
  obtain ⟨ax,ay⟩ := sig.modgcd md
  obtain ⟨p,hp⟩ := Int.dvd_add ax ay
  have h : (a:Int)*(j-y:Int)=b*(i-x:Int) := by
    simp only [form,Int.neg_mul,Int.mul_sub] at line ⊢;omega
  rw [Int.ofNat_add] at hp
  obtain ⟨r,s⟩ := parallel col
  have g : (a:Int)+b ≠ 0 := by omega
  refine ⟨p,Int.eq_of_mul_eq_mul_left g ?_,Int.eq_of_mul_eq_mul_left g ?_⟩
  · rw [← Int.mul_assoc _ (e:Int),Int.mul_comm _ (e:Int),r,Int.mul_assoc,← hp,
      Int.add_mul,Int.mul_add]
    omega
  · rw [← Int.mul_assoc _ (f:Int),Int.mul_comm _ (f:Int),s,Int.mul_assoc,← hp,
      Int.add_mul,Int.mul_add]
    omega

theorem decompose {p : Int} (hu : 0<a+b) (col : det a b e f = 0)
    (hx : (i:Int)-x=e*p) (hy : (j:Int)-y=f*p)
    (ex : x=r+a*k+c*l) (ey : y=s+b*k+d*l) :
    ∃ q : Nat, q ≤ a+b ∧ ∃ m : Int,
      (i:Int)=↑(r+e*q+c*l : Nat)+a*m ∧ (j:Int)=↑(s+f*q+d*l : Nat)+b*m := by
  obtain ⟨q,sq,hp⟩ := signed_residue (show 0 < (a:Int)+b by omega) p
  obtain ⟨m,pm⟩ := hp
  obtain ⟨m1,m2⟩ := parallel col
  refine ⟨q,by omega,k+((e:Int)+f)*m,?_,?_⟩
  · rw [show p=(q:Int)+((a:Int)+b)*m by omega,Int.mul_add,← Int.mul_assoc _ _ m,m1,
       Int.mul_assoc,ex] at hx
    simp only [Int.ofNat_add,Int.ofNat_mul,Int.mul_add (a:Int) k] at hx ⊢
    omega
  · rw [show p=(q:Int)+((a:Int)+b)*m by omega,Int.mul_add,← Int.mul_assoc _ _ m,m2,
       Int.mul_assoc,ey] at hy
    simp only [Int.ofNat_add,Int.ofNat_mul,Int.mul_add (b:Int) k] at hy ⊢
    omega

theorem unpack {m : Int} (z : form α β c d=0)
    (hx : (i:Int)=↑(r+c*l:Nat)+a*m) (hy : (j:Int)=↑(s+d*l:Nat)+b*m) :
    form α β i j = form α β r s + form α β a b*m := by
  rw [show form α β i j = form α β r s + form α β a b*m + form α β c d*l by
    unfold form;rw [hx,hy]
    simp only [Int.ofNat_add,Int.ofNat_mul,Int.mul_add,Int.add_mul,Int.mul_assoc];omega]
  rw [z,Int.zero_mul,Int.add_zero]

end ILR.Joint.Free
