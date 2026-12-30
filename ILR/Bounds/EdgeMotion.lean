import ILR.Bounds.EdgeGlide

namespace ILR.Joint.Free
variable {n t B P D x y i j a b c d e f g h r s k l : Nat} {α β : Int}
  {G : Graph n} {u v w z : Fin n} {S : List (Fin n)}

theorem welded_pair (sc : SCCBound G t)
    (sig : Signature t (t*B) P x y i j) (diff : ¬(x=i ∧ y=j)) (hu : u∈S) (hv : v∈S)
    (cu : Circuit G u a b) (cv : Circuit G v c d)
    (hr : r+s+toll t ≤ B) (hp : 0 < det a b c d)
    (gu : Strip (t*B) a b x y → Weld G t P u a b)
    (gv : Strip (t*B) c d x y → Weld G t P v c d)
    (pay : Cross (t*B) a b c d x y → Assist G P u v)
    (hit : Hit2 r s a b c d x y) :
    ∃ p q, Combo (ReturnAt G S) p q ∧ i=r+p ∧ j=s+q := by
  have un := (cu.size sc).2
  have vn := (cv.size sc).2
  have ua := from_cycles (show Cycles G S a b from ⟨u,hu,cu⟩)
  have va := from_cycles (show Cycles G S c d from ⟨v,hv,cv⟩)
  by_cases cx : Cross (t*B) a b c d x y
  · have le := Nat.mul_le_mul (show a≤t by omega) (show d≤t by omega)
    have dt : (det a b c d).toNat ≤ t*t := by
      unfold det; rw [← Int.ofNat_mul,← Int.ofNat_mul]; omega
    obtain ⟨p,q,combo,small,di,dj⟩ := (pay cx).borrow sc sig hu hv hp dt
    obtain ⟨_,_⟩ := (sig.cross un vn).mp cx
    have sz : r+p+(s+q) ≤ B := by omega
    obtain ⟨m,l⟩ := (cramer_iff hp).mp hit
    have re : Hit2 (r+p) (s+q) a b c d i j := by
      refine (cramer_iff hp).mpr ⟨⟨?_,translate _ _ di dj m.2⟩,⟨?_,translate _ _ di dj l.2⟩⟩
      · have := offset (α:=d) (β:=-(c:Int)) (n:=t) sz (by omega) (by omega)
        unfold first; omega
      · have := offset (α:=-(b:Int)) (β:=a) (n:=t) sz (by omega) (by omega)
        unfold second; omega
    obtain ⟨k,l,hx,hy⟩ := re
    exact ⟨_,_,(combo.add (.mul ua k)).add (.mul va l),by omega,by omega⟩
  · obtain ⟨⟨pm,_⟩,⟨pl,_⟩⟩ := (cramer_iff hp).mp hit
    obtain ⟨k,l,ex,ey⟩ := hit
    have fu := offset (α:=-(b:Int)) (β:=a) (n:=t) (r:=r) (s:=s) (B:=B)
      (by omega) (by omega) (by omega)
    have fv := offset (α:=d) (β:=-(c:Int)) (n:=t) (r:=r) (s:=s) (B:=B)
      (by omega) (by omega) (by omega)
    by_cases hz : form (-(b:Int)) a x y ≤ (t*B:Nat)
    · have z : Strip (t*B) a b x y := by unfold Strip; unfold second at pl; omega
      have pos : 0<form d (-(c:Int)) a b := by
        simp only [form,det,Int.neg_mul,Int.mul_neg,Int.mul_comm] at hp ⊢;omega
      have zero : form d (-(c:Int)) c d=0 := by
        simp only [form,Int.neg_mul,Int.mul_neg,Int.mul_comm];omega
      obtain ⟨p,q,co,hi,hj⟩ := glide sc sig diff (by omega) (by omega) pos zero
        hu cu hr z (gu z) ex ey
      exact ⟨_,_,co.add (.mul va l),by omega,by omega⟩
    · have z : Strip (t*B) c d x y := by
        unfold Strip; unfold first at pm
        have := flip_form c d x y
        unfold Cross at cx;omega
      have pos : 0<form (-(b:Int)) a c d := by
        simp only [form,det,Int.neg_mul,Int.mul_neg,Int.mul_comm] at hp ⊢;omega
      have zero : form (-(b:Int)) a a b=0 := by
        simp only [form,Int.neg_mul,Int.mul_neg,Int.mul_comm];omega
      obtain ⟨p,q,co,hi,hj⟩ := glide (k:=l) (l:=k) sc sig diff (by omega) (by omega)
        pos zero hv cv hr z (gv z) (by omega) (by omega)
      exact ⟨_,_,co.add (.mul ua k),by omega,by omega⟩

end ILR.Joint.Free
