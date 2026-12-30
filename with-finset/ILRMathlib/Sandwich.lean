import ILRMathlib.Exponential
import ILRMathlib.Commuting
import ILR.Bounds.GraphLower

namespace ILR.FMII.System
open ILR.Joint
open ILR.Joint.Free
open ILR.Joint.Bridge

variable {n k : Nat}

/-- The bridge, converted to the same real FM-II cone and positive-horizon
    convention as the upper bounds. No finite-search assumption is used. -/
theorem system_lower (h : 2≤k) (space : 20*k≤n+4) (l : Nat) :
    ∃ (A : System n (n+1)) (hr : A.LocallyReachable),
      cutValue k ≤ A.lri hr * overhead k l := by
  obtain ⟨G,U,t,b,f⟩ := graph_lower h space l
  have ht : 0<t := ((f t).mpr (Nat.le_refl _)).1
  obtain ⟨hr,eq⟩ := fromGraph_exact G U t ht f
  exact ⟨fromGraph G U,hr,by rwa [eq]⟩

def Global (n t : Nat) : Prop :=
  ∀ m (A : System n m) (hr : A.LocallyReachable), A.lri hr ≤ t

theorem global_exp (hn : 0<n) : Global n (exponential n) :=
  fun _ A hr => A.exponential_lri hn hr

/-- The least uniform LRI bound over all finite numbers of input channels.
    The value at dimension zero is just a placeholder. -/
noncomputable def worst (n : Nat) :=
  if h : 0<n then Classical.choose (least_exists _ (global_exp h)) else 1

theorem worst_spec (hn : 0<n) : Global n (worst n) ∧ ∀ t, Global n t → worst n ≤ t := by
  rw [worst,dif_pos hn]
  exact Classical.choose_spec (least_exists _ (global_exp hn))

theorem attained (hn : 36≤n) :
    ∃ (m : Nat) (A : System n m) (hr : A.LocallyReachable), A.lri hr = worst n := by
  obtain ⟨maximal,least⟩ := worst_spec (n:=n) (by omega)
  obtain ⟨B,hb,_⟩ := system_lower (n:=n) (k:=2) (by decide) (by omega) 0
  have pos := (B.lri_spec hb).1
  have le := maximal _ B hb
  by_contra bad
  have smaller : Global n (worst n-1) := by
    intro m A hr
    have ne : A.lri hr ≠ worst n := fun e => bad ⟨m,A,hr,e⟩
    have := maximal m A hr
    omega
  have := least _ smaller
  omega

theorem worst_lower (h : 2≤k) (space : 20*k≤n+4) (l : Nat) :
    cutValue k ≤ worst n * overhead k l := by
  obtain ⟨A,hr,b⟩ := system_lower h space l
  exact Nat.le_trans b (Nat.mul_le_mul_right _ ((worst_spec (n:=n) (by omega)).1 _ A hr))

theorem worst_upper (hn : 0<n) (k j : Nat) :
    worst n ≤ Free.cap n n (sumCost n k (cutValue n) (edgeCost n j)) := by
  apply (worst_spec hn).2
  intro m A hr
  exact A.edge_lri hr hn (all_scc A.graph)
    ((cut_spec n).1.edge_budget (charge_edge hn j) hn k (all_scc _))

theorem worst_exp (hn : 0<n) : worst n ≤ 2^(18 * ((root (Nat.log2 n) + 1) * n)) :=
  (worst_spec hn).2 _ (global_exp hn)

/-- A two-sided, purely integer comparison with one and the same arithmetic
    cut extremum. This does not identify the optimal logarithmic order. -/
theorem sandwich (hn : 36≤n) (l k j : Nat) :
    cutValue ((n+4)/20) ≤ worst n * overhead ((n+4)/20) l ∧
    worst n ≤ Free.cap n n (sumCost n k (cutValue n) (edgeCost n j)) :=
  ⟨worst_lower (by omega) (by omega) l,worst_upper (by omega) k j⟩

end ILR.FMII.System
