import ILR.Bounds.Borrow

namespace ILR.Joint.Free
variable {n m t P Q D i j x y : Nat} {G : Graph n} {A : InputSupport n}
         {v : Fin n} {U : Inputs n m} {S : List (Fin n)}

/-- A point-dependent cut for every target state and input at once. -/
structure Paid (G : Graph n) (D P x y : Nat) : Prop where
  pos : 0<P
  one : ∀ u a b, Circuit G u a b → Strip D a b x y → Nat.gcd a b ∣ P
  two : ∀ u v a b c d, Circuit G u a b → Circuit G v c d →
    (Path G u v ∨ Path G v u) → 0<det a b c d → Cross D a b c d x y → Assist G P u v

theorem Paid.move (md : Paid G D P x y) (sc : SCCBound G t)
    (sig : Signature t D Q x y i j) : Paid G D P i j := by
  refine ⟨md.pos,?_,?_⟩
  · intro u a b h z
    exact md.one u a b h ((sig.strip (h.size sc).2).mpr z)
  · intro u v a b c d h g le hp z
    exact md.two u v a b c d h g le hp ((sig.cross (h.size sc).2 (g.size sc).2).mpr z)

def barrier (n t : Nat) := t*(t*n+excess t+toll t)

def cap (n t Q : Nat) := 4*t*(barrier n t+Q)
theorem cap_pos (ht : 0<t) (hp : 0<P) : 0 < cap n t P :=
  Nat.mul_pos (Nat.mul_pos (by decide) ht) (Nat.add_pos_right _ hp)

/-- DISTINCT points need NOT use the same modulus. -/
def Budget (G : Graph n) (t Q : Nat) :=
  ∀ x y, ∃ P, P ≤ Q ∧ Paid G (barrier n t) P x y

/-- The cut test has a finite domain independent of the proposed modulus cap Q. -/
def FiniteBudget (G : Graph n) (t Q : Nat) :=
  ∀ x y, x+y ≤ cap n t 1 → ∃ P, P ≤ Q ∧ Paid G (barrier n t) P x y

theorem finite_cut_iff (sc : SCCBound G t) (ht : 0<t) :
    FiniteBudget G t Q ↔ Budget G t Q := by
  refine ⟨?_,fun h x y _ => h x y⟩
  intro h x y
  obtain ⟨i,j,_,_,le,sig⟩ := clip_point ht (show 0<1 by decide) (barrier n t) x y
  obtain ⟨P,p,md⟩ := h i j le
  exact ⟨P,p,md.move sc sig.symm⟩

theorem Budget.pos (b : Budget G t Q) : 0<Q := by
  obtain ⟨P,s,h⟩ := b 0 0
  exact Nat.lt_of_lt_of_le h.pos s

theorem move_combo {F : Nat → Nat → Prop} {r s : Nat} (g : Combo (Cycles G S) x y)
    (sc : SCCBound G t) (ht : 0<t) (pay : Paid G (barrier n t) P (r+x) (s+y))
    (ch : Chain G S) (hr : r+s≤t*n) (safe : ∀ i j, Combo (ReturnAt G S) i j → F (r+i) (s+j))
    (sig : Signature t (barrier n t) P (r+x) (s+y) i j) : F i j := by
  have ok := fun p q (h : Cycles G S p q) => h.length sc
  unfold barrier at sig pay
  by_cases ne : ∃ p q, Cycles G S p q
  · obtain ⟨p,q,z⟩ := ne
    obtain ⟨a,b,c,d,u,v,f⟩ := extremes ok z
    obtain ⟨up,un⟩ := ok _ _ u
    obtain ⟨vp,vn⟩ := ok _ _ v
    have small := fun p q h => (ok p q h).2
    have de := (f _ _ v).1
    by_cases pos : 0 < det a b c d
    · have le := Nat.mul_le_mul (show a≤t by omega) (show d≤t by omega)
      have dt : (det a b c d).toNat ≤ t*t := by
        unfold det; rw [← Int.ofNat_mul,← Int.ofNat_mul]; omega
      obtain ⟨e,l,k,h,res,cap,eq,eq'⟩ :=
        g.rest small (positive_frame f pos) (by omega) dt
      obtain ⟨w,wm,cu⟩ := u
      obtain ⟨w',wm',cv⟩ := v
      obtain ⟨p',q',detour,rfl,rfl⟩ := assisted_pair (r:=r+e) (s:=s+l) sc sig wm wm'
        cu cv (by omega) pos (pay.one _ _ _ cu) (pay.one _ _ _ cv)
        (pay.two _ _ _ _ _ _ cu cv (ch w wm w' wm') pos) ⟨k,h,by omega,by omega⟩
      simpa only [Nat.add_assoc] using safe _ _ ((res.mono (fun _ _ z => from_cycles z)).add detour)
    · have le : t ≤ t*t := by simpa using Nat.mul_le_mul_left t (show 1≤t by omega)
      obtain ⟨e,l,k,h,res,cap,eq,eq'⟩ :=
        g.rest small (flat_frame f (by omega) vp) up (by omega)
      simp only [Nat.zero_mul,Nat.add_zero] at eq eq'
      obtain ⟨w,_,cu⟩ := id u
      obtain ⟨K,rfl,rfl⟩ := sig.single (r:=r+e) (s:=s+l) (by omega) un up
        (pay.one _ _ _ cu (single_strip (r:=r+e) (s:=s+l) (by omega) un ⟨k,by omega,by omega⟩))
        ⟨k,by omega,by omega⟩
      simpa only [Nat.add_assoc] using safe _ _ ((res.add (.mul u K)).mono (fun _ _ z => from_cycles z))
  · cases g with
    | zero =>
      obtain ⟨rfl,rfl⟩ := sig.base ht (by omega)
      exact safe _ _ .zero
    | step _ h => exact (ne ⟨_,_,h⟩).elim


theorem cut_move (sc : SCCBound G t) (ht : 0<t) (md : Paid G (barrier n t) P x y)
    (sig : Signature t (barrier n t) P x y i j)
    (w : InputWalk G A x y v) : InputWalk G A i j v := by
  obtain ⟨r,s,h,k,S,le,rfl,rfl,g,ch,f⟩ := colored_route sc w
  exact move_combo (F := fun a b => InputWalk G A a b v) g sc ht md ch le f sig

theorem cut_endpoints (sc : SCCBound G t) (ht : 0<t) (b : Budget G t Q) (x y : Nat) :
    ∃ i j, i ≤ x ∧ j ≤ y ∧ i+j ≤ cap n t Q ∧
      ∀ (A : InputSupport n) (v : Fin n), InputWalk G A x y v ↔ InputWalk G A i j v := by
  obtain ⟨P,pq,md⟩ := b x y
  obtain ⟨i,j,xi,yj,h,sig⟩ := clip_point ht md.pos (barrier n t) x y
  have le := Nat.mul_le_mul_left (4*t) (Nat.add_le_add_left pq (barrier n t))
  exact ⟨i,j,xi,yj,Nat.le_trans h le,fun _ _ =>
    ⟨cut_move sc ht md sig,cut_move sc ht (md.move sc sig) sig.symm⟩⟩

theorem cut_compress (sc : SCCBound G t) (ht : 0<t) (b : Budget G t Q)
    (A : InputSupport n) : Surgery.Compressible G A (cap n t Q) := by
  intro x y s big pt
  obtain ⟨i,j,le,ly,small,e⟩ := cut_endpoints sc ht b x y
  have h := (e A s).mp (inputPoint_iff.mp pt).1
  refine ⟨i,j,le,ly,?_,by omega,h,fun v w => (e A v).mpr w⟩
  cases h <;> omega

theorem cut_bound (sc : SCCBound G t) (ht : 0<t) (b : Budget G t Q)
    (h : LocallyReachable G U) : IsReachableIn G U (cap n t Q) :=
  Surgery.bound (cap_pos ht b.pos) (fun _ => cut_compress sc ht b _) h

theorem cut_iff (sc : SCCBound G t) (ht : 0<t) (b : Budget G t Q) (U : Inputs n m) :
    LocallyReachable G U ↔ IsReachableIn G U (cap n t Q) :=
  ⟨cut_bound sc ht b,fun h => ⟨_,h⟩⟩

end ILR.Joint.Free
