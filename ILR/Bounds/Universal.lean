import ILR.Bounds.Pump

namespace ILR.Joint
variable {n m x y : Nat} {v : Fin n} {G : Graph n} {U : Support n}

/-- State-only length is at most n²−1; one extra step remains available
    for the colored injection. No acyclicity or SCC conditions. -/
theorem walk_skeleton (g : Walk G U x y v) :
    ∃ r s i j S, r+s+1≤n*n ∧ x=r+i ∧ y=s+j ∧ Combo (LoopAt G S) i j ∧
      Pump G U S r s v := by
  obtain ⟨S,u,r,s,a,b,p,q,L,nd,len,pump,c,tr,ndL,_,hx,hy⟩ := plan g
  have := Nat.mul_le_mul_left n (size nd)
  have := tr.short ndL
  exact ⟨r+p,s+q,a,b,S,by omega,by omega,by omega,c,pump.append tr.walk⟩

theorem all_skeleton (G : Graph n) (A : InputSupport n) : Skeleton G A (n*n) := by
  intro x y v g
  cases g with
  | red f =>
    obtain ⟨r,s,i,j,S,cap,hx,hy,c,pump⟩ := walk_skeleton f
    refine ⟨r+1,s,i,j,LoopAt G S,by omega,by omega,hy,c,
      fun _ _ h => ⟨h.1,h.2.1⟩,?_⟩
    intro a b h
    rw [Nat.add_right_comm r 1 a]
    exact .red (pump a b h)
  | blue f =>
    obtain ⟨r,s,i,j,S,cap,hx,hy,c,pump⟩ := walk_skeleton f
    refine ⟨r,s+1,i,j,LoopAt G S,by omega,hx,by omega,c,
      fun _ _ h => ⟨h.1,h.2.1⟩,?_⟩
    intro a b h
    rw [Nat.add_right_comm s 1 b]
    exact .blue (pump a b h)

/-- An explicit (not sharp) system-independent triangle. -/
def universal (n : Nat) := cap n (n*n + excess n)

theorem all_invariant (hn : 0<n) (G : Graph n) (A : InputSupport n) :
    Invariant G A (n*(n*n + excess n)) (period (n*n)) :=
  (all_skeleton G A).covered.invariant hn

/-- Preserve every endpoint of the specified channel at the same time,
    and in fact every endpoint of every channel, with one replacement
    independent even of the graph. -/
theorem all_endpoints (hn : 0<n) (x y : Nat) :
    ∃ i j, i ≤ x ∧ j ≤ y ∧ i+j ≤ universal n ∧
      ∀ (G : Graph n) (A : InputSupport n) (v : Fin n),
        InputWalk G A x y v ↔ InputWalk G A i j v := by
  obtain ⟨i,j,xi,yj,le,sig⟩ := representative hn (period_pos (n*n))
    (Nat.lt_succ_self (n*(n*n + excess n)+2*n)) x y
  exact ⟨i,j,xi,yj,le,fun G A v => all_invariant hn G A _ _ _ _ sig v⟩

theorem all_bound (hn : 0<n) {A : Inputs n m} (h : LocallyReachable G A) :
    IsReachableIn G A (universal n) :=
  covered_bound hn (fun r => (all_skeleton G (A r)).covered) h

theorem all_iff (hn : 0<n) (G : Graph n) (A : Inputs n m) :
    LocallyReachable G A ↔ IsReachableIn G A (universal n) :=
  ⟨all_bound hn, fun h => ⟨_,h⟩⟩

end ILR.Joint
