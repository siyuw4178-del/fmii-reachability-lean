import ILR.Bounds.Clip

namespace ILR.Joint
variable {n m t P i j x y : Nat} {G : Graph n} {A : InputSupport n}
         {v : Fin n} {U : Inputs n m}

/-- t limits each SCC. There is no bound on the number of SCCs,
    the number of channels or the number of routes through the graph. -/
def structural (n t P : Nat) := 4*t*(t*(t*n+excess t)+P)

theorem structural_pos (ht : 0<t) (hp : 0<P) : 0 < structural n t P :=
  Nat.mul_pos (Nat.mul_pos (by decide) ht) (Nat.add_pos_right _ hp)

theorem structural_move (sc : SCCBound G t) (ht : 0<t) (mod : Modulus G P)
    (sig : Signature t (t*(t*n+excess t)) P x y i j)
    (w : InputWalk G A x y v) : InputWalk G A i j v := by
  obtain ⟨r,s,h,k,S,le,rfl,rfl,g,ch,f⟩ := colored_route sc w
  exact g.move_exact (F := fun a b => InputWalk G A a b v) ht
    (fun _ _ h => h.length sc) (mod.pays ch) le f sig

theorem structural_endpoints (ht : 0<t) (hp : 0<P) (n x y : Nat) :
    ∃ i j, i ≤ x ∧ j ≤ y ∧ i+j ≤ structural n t P ∧
      ∀ G : Graph n, SCCBound G t → Modulus G P →
        ∀ (A : InputSupport n) (v : Fin n), InputWalk G A x y v ↔ InputWalk G A i j v := by
  obtain ⟨i,j,xi,yj,le,sig⟩ := clip_point ht hp (t*(t*n+excess t)) x y
  exact ⟨i,j,xi,yj,le,fun _ sc m _ _ =>
    ⟨structural_move sc ht m sig,structural_move sc ht m sig.symm⟩⟩

theorem structural_compress (sc : SCCBound G t) (ht : 0<t) (mod : Modulus G P)
    (A : InputSupport n) : Surgery.Compressible G A (structural n t P) := by
  intro x y s big pt
  obtain ⟨i,j,le,ly,small,e⟩ := structural_endpoints ht mod.pos n x y
  have h := (e G sc mod A s).mp (inputPoint_iff.mp pt).1
  refine ⟨i,j,le,ly,?_,by omega,h,fun v w => (e G sc mod A v).mpr w⟩
  cases h <;> omega

theorem structural_bound (sc : SCCBound G t) (ht : 0<t) (mod : Modulus G P)
    (h : LocallyReachable G U) : IsReachableIn G U (structural n t P) :=
  Surgery.bound (structural_pos ht mod.pos) (fun _ => structural_compress sc ht mod _) h

theorem structural_iff (sc : SCCBound G t) (ht : 0<t) (mod : Modulus G P) (U : Inputs n m) :
    LocallyReachable G U ↔ IsReachableIn G U (structural n t P) :=
  ⟨structural_bound sc ht mod,fun h => ⟨_,h⟩⟩

theorem small_scc_iff (sc : SCCBound G t) (ht : 0<t) (U : Inputs n m) :
    LocallyReachable G U ↔ IsReachableIn G U (structural n t (period (t*t))) :=
  structural_iff sc ht (coarse sc) U

theorem all_improved (hn : 0<n) (G : Graph n) (U : Inputs n m) :
    LocallyReachable G U ↔ IsReachableIn G U (structural n n (period (n*n))) :=
  small_scc_iff (all_scc G) hn U

end ILR.Joint
