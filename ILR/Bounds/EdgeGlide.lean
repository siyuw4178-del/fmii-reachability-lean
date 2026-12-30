import ILR.Bounds.EdgeArithmetic

namespace ILR.Joint.Free
variable {n t B P D x y i j a b c d e f g h r s k l : Nat} {α β : Int}
  {G : Graph n} {u v w z : Fin n} {S : List (Fin n)}

/-- An intersecting parallel circle. The old circle is taken once,
    with as many repetitions of the new one as needed at the shared vertex. -/
def Weld (G : Graph n) (t P : Nat) (u : Fin n) (a b : Nat) :=
  ∃ e f, e+f ≤ t ∧ det a b e f=0 ∧ e+f ∣ P ∧
    ∀ l, Walk G (single u) (a+e*l) (b+f*l) u

theorem reserved (h : e+f ≤ t) (j : k≤t) : e*k+f*k ≤ toll t := by
  have g := Nat.mul_le_mul h j
  rw [Nat.add_mul] at g
  by_cases z : t=0
  · subst t;simp [toll] at *;omega
  have le := Nat.mul_le_mul_right (t*t) (show 1≤t by omega)
  rw [Nat.one_mul] at le
  unfold toll;omega

theorem glide (sc : SCCBound G t)
    (sig : Signature t (t*B) P x y i j) (diff : ¬(x=i ∧ y=j))
    (ha : -(t:Int)≤α ∧ α≤t) (hb : -(t:Int)≤β ∧ β≤t)
    (pos : 0<form α β a b) (zero : form α β c d=0)
    (hu : u∈S) (cu : Circuit G u a b) (hr : r+s+toll t ≤ B)
    (stripe : Strip (t*B) a b x y) (weld : Weld G t P u a b)
    (ex : x=r+a*k+c*l) (ey : y=s+b*k+d*l) :
    ∃ p q, Combo (ReturnAt G S) p q ∧ i=r+p+c*l ∧ j=s+q+d*l := by
  obtain ⟨e,f,sz,col,md,g⟩ := weld
  obtain ⟨up,un⟩ := cu.size sc
  have lock := (sig.freeze (α:=-(b:Int)) (β:=a) (by omega) (by omega) stripe).symm
  obtain ⟨p,hx,hy⟩ := run sig lock up col md
  obtain ⟨q,small,m,xi,yj⟩ := decompose up col hx hy ex ey
  have len := reserved sz (Nat.le_trans small un)
  have mp : 0<m := by
    apply Classical.byContradiction;intro bad
    have upper := offset (n:=t) (B:=B) (r:=r+e*q) (s:=s+f*q) (by omega) ha hb
    have bound := offset (n:=t) (B:=B) (r:=r) (s:=s) (by omega) ha hb
    have low := (sig.signs α β _ ha hb bound).2
    have u := unpack zero xi yj
    have v : form α β x y = form α β r s + form α β a b*k := by
      apply unpack (c:=c) (d:=d) (l:=l) zero
      · rw [ex];simp only [Int.ofNat_add,Int.ofNat_mul];omega
      · rw [ey];simp only [Int.ofNat_add,Int.ofNat_mul];omega
    have le := Int.mul_le_mul_of_nonneg_left (show m≤0 by omega)
      (Int.le_of_lt pos)
    rw [Int.mul_zero] at le
    have := Int.mul_nonneg (Int.le_of_lt pos) (Int.ofNat_nonneg k)
    have eq := sig.symm.freeze ha hb (by omega)
    exact diff (pin lock pos eq)
  have ca : ReturnAt G S a b := ⟨_,hu,cu.walk⟩
  have we : ReturnAt G S (a+e*q) (b+f*q) := ⟨_,hu,g q⟩
  refine ⟨_,_,(Combo.mul ca (m.toNat-1)).step we,?_,?_⟩
  · have p : ↑(a*((m.toNat-1)+1) : Nat)=(a:Int)*m := by
      rw [show (m.toNat-1)+1=m.toNat by omega,Int.ofNat_mul,Int.toNat_of_nonneg (by omega)]
    rw [Nat.mul_succ] at p
    omega
  · have p : ↑(b*((m.toNat-1)+1) : Nat)=(b:Int)*m := by
      rw [show (m.toNat-1)+1=m.toNat by omega,Int.ofNat_mul,Int.toNat_of_nonneg (by omega)]
    rw [Nat.mul_succ] at p
    omega

end ILR.Joint.Free
