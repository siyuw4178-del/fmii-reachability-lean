import ILRMathlib.MatrixResponse
import ILRMathlib.PositiveCone
import ILR.Bounds.Acyclic
import Mathlib.Data.Nat.Find

namespace ILR.FMII

/-- Each valid triple is one column, with a single coefficient for that
channel at that displacement. Excludes the all-zero displacement. -/
abbrev ColumnIndex (m N : Nat) :=
  {t : Fin m × Fin (N+1) × Fin (N+1) // 0 < t.2.1.val+t.2.2.val ∧ t.2.1.val+t.2.2.val ≤ N}

noncomputable def System.horizonCol (A : System n m) (N : Nat)
    (c : ColumnIndex m N) : Vec n :=
  A.column c.val.1 c.val.2.1.val c.val.2.2.val

/-- The literal horizon matrix, assembled from the response columns. -/
noncomputable def System.horizonMatrix (A : System n m) (N : Nat) :
    Matrix (Fin n) (ColumnIndex m N) ℝ :=
  fun v c => A.response c.val.2.1.val c.val.2.2.val v c.val.1

theorem System.horizonCol_eq (A : System n m) (N : Nat) (c : ColumnIndex m N)
    (v : Fin n) : A.horizonCol N c v = A.horizonMatrix N v c :=
  A.column_eq_response _ _ _ _

def System.coneFull (A : System n m) (N : Nat) : Prop :=
  ILR.ConeFull (A.horizonCol N)

theorem System.coneFull_matrix (A : System n m) (N : Nat) :
    A.coneFull N ↔ ILR.ConeFull (fun c v => A.horizonMatrix N v c) := by
  unfold System.coneFull
  have h : A.horizonCol N = fun c v => A.horizonMatrix N v c :=
    funext (fun c => funext (A.horizonCol_eq N c))
  rw [h]

theorem System.cone_iff (A : System n m) (N : Nat) (hN : 0 < N) :
    A.coneFull N ↔ IsReachableIn A.graph A.inputs N := by
  unfold System.coneFull IsReachableIn
  rw [ILR.positive_cone_iff (A.horizonCol N) (fun c => A.column_nonneg c.val.1 c.val.2.1.val c.val.2.2.val)]
  constructor
  · intro h
    refine ⟨hN, ?_⟩
    intro s
    obtain ⟨⟨⟨r,i,j⟩, hp, hb⟩, hs⟩ := h s
    refine ⟨r, i, j, hp, hb, ?_⟩
    intro v
    rw [← A.column_support]
    apply Bool.eq_iff_iff.mpr
    simpa [support, single] using hs v
  · rintro ⟨_, h⟩ s
    obtain ⟨r,i,j,hp,hb,hs⟩ := h s
    refine ⟨⟨(r,i,j),hp,hb⟩, ?_⟩
    intro v
    have e := hs v
    rw [← A.column_support] at e
    have e' := Bool.eq_iff_iff.mp e
    simpa [System.horizonCol, support, single] using e'

/-- Concrete instance of the previously abstract interface. -/
noncomputable def matrixBridge (n m : Nat) : MatrixBridge (System n m) n m where
  graph := System.graph
  inputs := System.inputs
  columnSupport A r i j := support (A.column r i j)
  coneFull := System.coneFull
  column_spec A r i j v := congrFun (A.column_support r i j) v
  cone_spec := System.cone_iff

def System.LocallyReachable (A : System n m) : Prop :=
  ∃ N, 0 < N ∧ A.coneFull N

theorem System.acyclic_cone_iff (A : System n m) (hn : 0 < n)
    (hD : IsAcyclic A.graph) : A.LocallyReachable ↔ A.coneFull n := by
  constructor
  · rintro ⟨N,hN,h⟩
    exact (A.cone_iff n hn).mpr (acyclic_bound hn hD ⟨N,(A.cone_iff N hN).mp h⟩)
  · exact fun h => ⟨n,hn,h⟩

theorem System.pathCap_cone_iff (A : System n m) (H : Nat)
    (hH : PathCap A.graph H) : A.LocallyReachable ↔ A.coneFull (H+1) := by
  have hp : 0 < H+1 := by omega
  constructor
  · rintro ⟨N,hN,h⟩
    exact (A.cone_iff _ hp).mpr (pathCap_bound hH ⟨N,(A.cone_iff N hN).mp h⟩)
  · exact fun h => ⟨H+1,hp,h⟩

/-- The minimal positive horizon, defined only for locally reachable systems. -/
noncomputable def System.lri (A : System n m) (h : A.LocallyReachable) : Nat := by
  classical
  exact Nat.find h

theorem System.lri_spec (A : System n m) (h : A.LocallyReachable) :
    0 < A.lri h ∧ A.coneFull (A.lri h) := by
  classical
  exact Nat.find_spec h

theorem System.lri_min (A : System n m) (h : A.LocallyReachable) (N : Nat)
    (hN : 0 < N) (hCone : A.coneFull N) : A.lri h ≤ N := by
  classical
  exact Nat.find_min' h ⟨hN,hCone⟩

theorem System.acyclic_lri_bound (A : System n m) (h : A.LocallyReachable)
    (hn : 0 < n) (hD : IsAcyclic A.graph) : A.lri h ≤ n :=
  A.lri_min h n hn ((A.acyclic_cone_iff hn hD).mp h)

theorem System.acyclic_lri_height (A : System n m) (h : A.LocallyReachable)
    (hn : 0 < n) (hD : IsAcyclic A.graph) :
    ∃ H, PathCap A.graph H ∧ HasLength A.graph H ∧ A.lri h ≤ H+1 ∧ H+1 ≤ n := by
  obtain ⟨H, hle, hcap, hlen, _⟩ := acyclic_exact_horizon hn hD
  exact ⟨H,hcap,hlen,A.lri_min h _ (by omega) ((A.pathCap_cone_iff H hcap).mp h),hle⟩

end ILR.FMII

