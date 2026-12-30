import ILRMathlib.PeelComparison
import ILRMathlib.SuperExponential
import ILR.Bounds.SerialScale

namespace ILR.FMII.System
open ILR.Joint
open ILR.Joint.Free
open ILR.Joint.Bridge
open ILR.Joint.Residue
variable {n k N : Nat}

def OneGlobal (n t : Nat) : Prop :=
  ∀ (A : System n 1) (hr : A.LocallyReachable), A.lri hr ≤ t

theorem one_exists (hn : 0<n) : OneGlobal n (worst n) :=
  fun A hr => (worst_spec hn).1 1 A hr

noncomputable def oneWorst (n : Nat) :=
  if h : 0<n then Classical.choose (least_exists _ (one_exists h)) else 1

theorem one_spec (hn : 0<n) : OneGlobal n (oneWorst n) ∧ ∀ t, OneGlobal n t → oneWorst n ≤ t := by
  rw [oneWorst,dif_pos hn]
  exact Classical.choose_spec (least_exists _ (one_exists hn))

theorem one_range (hn : 0<n) : 0<oneWorst n ∧ oneWorst n ≤ worst n := by
  obtain ⟨A,_,_,hr,eq⟩ := commuting_one_colour_lri_sharp hn
  have e := (one_spec hn).1 A hr
  rw [eq] at e
  exact ⟨Nat.lt_of_lt_of_le hn e,(one_spec hn).2 _ (one_exists hn)⟩

theorem one_attained (hn : 0<n) :
    ∃ (A : System n 1) (hr : A.LocallyReachable), A.lri hr = oneWorst n := by
  obtain ⟨maximal,least⟩ := one_spec hn
  have pos := (one_range hn).1
  by_contra bad
  have smaller : OneGlobal n (oneWorst n-1) := by
    intro A hr
    have ne : A.lri hr ≠ oneWorst n := fun e => bad ⟨A,hr,e⟩
    have := maximal A hr
    omega
  have := least _ smaller
  omega

theorem graph_min {G : Graph n} {U : Inputs n 1} (h : ILR.LocallyReachable G U) :
    ∃ hr : (fromGraph G U).LocallyReachable, IsReachableIn G U ((fromGraph G U).lri hr) := by
  obtain ⟨t,z⟩ := h
  have r : (fromGraph G U).LocallyReachable :=
    ⟨t,z.1,(fromGraph_cone_iff G U z.1).mpr z⟩
  obtain ⟨hp,hc⟩ := (fromGraph G U).lri_spec r
  exact ⟨r,(fromGraph_cone_iff G U hp).mp hc⟩

theorem single_lower (h : 2≤k) (space : 220*k≤N+26) (l : Nat) :
    ∃ (A : System N 1) (hr : A.LocallyReachable), cutValue k ≤ A.lri hr * overhead k l := by
  obtain ⟨G,U,e,w⟩ := Serial.graph_payment h space l
  obtain ⟨hr,v⟩ := graph_min e
  exact ⟨fromGraph G U,hr,w _ v⟩

theorem single_super (hn : threshold 8 ≤ (N+26)/220) :
    ∃ (A : System N 1) (hr : A.LocallyReachable),
      2^(gain ((N+26)/220)*((N+26)/220)/576) ≤ A.lri hr := by
  have : 20≤threshold 8 := by decide
  obtain ⟨A,hr,h⟩ := single_lower (N:=N) (k:=(N+26)/220) (by omega) (by omega)
    (cubeRoot ((N+26)/220))
  exact ⟨A,hr,transfer hn h⟩

theorem one_ceiling (room : 11*n+18≤N) : Trim.Ceiling n (oneWorst N) := by
  intro D h
  obtain ⟨G,U,e,w⟩ := Serial.one_graph h room
  obtain ⟨hr,v⟩ := graph_min e
  have := w _ v
  exact Nat.le_trans (by omega : D.size ≤ (fromGraph G U).lri hr)
    ((one_spec (by omega : 0<N)).1 _ _)

set_option exponentiation.threshold 4000 in
theorem single_scale (hn : 216≤N) :
    cutValue N ≤ oneWorst N^3600 * (N+1)^(101272*square (cubeRoot N)) :=
  Serial.same_scale hn (one_range (by omega)).1 (one_ceiling (by omega))

def singleThreshold := max cutoff (threshold (101272*2))

set_option exponentiation.threshold 15000 in
/-- Giving unrestricted finite-dimensional inputs instead of one input
    can only change the extremal LRI by an absolute power at the same n. -/
theorem single_compare (hn : singleThreshold≤N) :
    oneWorst N ≤ worst N ∧ worst N ≤ oneWorst N^14400 := by
  obtain ⟨c,t⟩ := Nat.max_le.mp hn
  have : 6400≤N := (Nat.max_le.mp c).1
  have u := one_range (n:=N) (by omega)
  have v := Serial.scale_free (by omega) t u.1 (one_ceiling (by omega))
  have g := Nat.le_trans (comparable c).2 (Nat.pow_le_pow_left v 2)
  rw [←Nat.pow_mul] at g
  exact ⟨u.2,g⟩

set_option exponentiation.threshold 15000 in
theorem single_no_base : ¬ ∃ B N : Nat, ∀ n ≥ N, OneGlobal n (B^n) := by
  rintro ⟨B,M,h⟩
  apply no_fixed_base
  refine ⟨B^14400,max (max singleThreshold M) 1,?_⟩
  intro n g m A hr
  obtain ⟨f,u⟩ := Nat.max_le.mp g
  obtain ⟨s,b⟩ := Nat.max_le.mp f
  have w := Nat.le_trans ((worst_spec u).1 m A hr) (single_compare s).2
  rw [←Nat.pow_mul,Nat.mul_comm,Nat.pow_mul]
  exact Nat.le_trans w (Nat.pow_le_pow_left ((one_spec u).2 _ (h n b)) _)

end ILR.FMII.System