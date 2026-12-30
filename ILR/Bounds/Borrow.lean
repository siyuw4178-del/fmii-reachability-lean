import ILR.Bounds.Detour

namespace ILR.Joint.Free
variable {n t B P D x y i j a b c d e f g h r s : Nat}
  {G : Graph n} {u v w z : Fin n} {S : List (Fin n)}

/-- The supporting pair can differ from the extreme pair of the actual walk. -/
def Assist (G : Graph n) (P : Nat) (u v : Fin n) :=
  ∃ e f g h, Access G u v e f ∧ Access G u v g h ∧
    0<det e f g h ∧ PairMod P e f g h

def toll (t : Nat) := 6*(t*(t*t))

theorem cost (h : a+b ≤ t) (p : i+j ≤ 2*t) (l : x ≤ D) (d : D ≤ t*t) :
    a*x+i*D+(b*x+j*D) ≤ 3*(t*(t*t)) := by
  have hv := Nat.mul_le_mul h (Nat.le_trans l d)
  have ht := Nat.mul_le_mul p d
  rw [Nat.add_mul] at hv
  rw [Nat.add_mul,Nat.mul_assoc] at ht
  omega

theorem Assist.borrow (pay : Assist G P u v) (sc : SCCBound G t)
    (sig : Signature t (t*B) P x y i j) (hu : u∈S) (hv : v∈S)
    (hp : 0 < det a b c d) (dt : (det a b c d).toNat ≤ t*t) :
    ∃ p q, Combo (ReturnAt G S) p q ∧ p+q ≤ toll t ∧
      det a b c d ∣ (i:Int)-x-p ∧ det a b c d ∣ (j:Int)-y-q := by
  obtain ⟨e,f,g,h,ac,bc,hp',z⟩ := pay
  obtain ⟨k,l,red,blue⟩ := shift sig hp' z
  obtain ⟨m,kb,rk⟩ := signed_residue hp k
  obtain ⟨o,lb,rl⟩ := signed_residue hp l
  have pos : 0<(det a b c d).toNat := by omega
  obtain ⟨A,C,fl,f'⟩ := ac.detour sc hu hv pos
  obtain ⟨B,D,gl,g'⟩ := bc.detour sc hu hv pos
  have fr : Combo (ReturnAt G S) (e*m+A*(det a b c d).toNat) (f*m+C*(det a b c d).toNat) := by
    simpa using (Combo.zero.step (f' m))
  refine ⟨_,_,fr.step (g' o),?_,adjust hp red rk rl,adjust hp blue rk rl⟩
  have := cost (ac.size sc) fl kb dt
  have := cost (bc.size sc) gl lb dt
  unfold toll
  omega

/-- Pay the two detours inside the reserved margin. Move the base, then
    use the old periods to fill the remaining two nonnegative coefficients. -/
theorem assisted_pair (sc : SCCBound G t)
    (sig : Signature t (t*B) P x y i j) (hu : u∈S) (hv : v∈S)
    (cu : Circuit G u a b) (cv : Circuit G v c d)
    (hr : r+s+toll t ≤ B) (hp : 0 < det a b c d)
    (gu : Strip (t*B) a b x y → Nat.gcd a b ∣ P)
    (gv : Strip (t*B) c d x y → Nat.gcd c d ∣ P)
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
  · obtain ⟨k,l,hx,hy⟩ := sig.pair_cut (by omega) un vn hp gu gv
      (fun f => (cx f).elim) hit
    exact ⟨_,_,(Combo.mul ua k).add (.mul va l),by omega,by omega⟩

end ILR.Joint.Free
