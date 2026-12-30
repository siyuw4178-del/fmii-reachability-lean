import ILR.Bounds.RunComplete

namespace ILR.Joint.Bridge
open Free
variable {a b c d i j k l n m x y r s t : Nat} {A B : Row}
variable {D : Machine} {u v : Node} {q : Slot} {e : Bool}

def Alone (D : Machine) (i j : Nat) (u : Node) :=
  Run D i j u ∧ ∀ v, Run D i j v → v=u

theorem hand_unique (D : Machine) (ht : 0<t) (bnd : t<D.M) :
    Alone D (D.R 0 t) (D.S 0 t) (.hand t) := by
  refine ⟨hand_run D 0 ht (by omega),?_⟩
  intro v f
  have h := f.sound
  have x := D.pos
  have y := D.pos'
  have eq : D.R 0 t + D.S 0 t = t := by simp [D.length]
  have pos : 0<D.R 0 t := by simp [Machine.R];omega
  have b : D.S 0 t ≤ 3*D.y-2 := by unfold Machine.M at bnd;simp [Machine.S];omega
  have low : D.M ≤ D.U+D.V := by unfold Machine.M Machine.U Machine.V;omega
  clear f
  cases v with
  | source => simp only [Match] at h;omega
  | hand l =>
    obtain ⟨g,z,p,w,d⟩ := h
    rw [w,d,D.length] at eq
    by_cases hp : p=0
    · subst p;simp at eq;rw [eq]
    have k : D.M ≤ D.M*p := Nat.le_mul_of_pos_right _ (by omega)
    omega
  | shade l => simp only [Match,Machine.maskRed] at h;omega
  | feed l => simp only [Match,Machine.feedRed,Machine.V] at h;omega
  | loc | one | two | finish | dead =>
    obtain ⟨_,_,_,_,_⟩ := h;omega

theorem mask_run (D : Machine) (p : Nat) (bnd : p≤1) :
    Run D (D.R p D.M) (D.S p D.M) (.shade (D.M*p+D.M)) := by
  have := D.pos
  have := D.pos'
  have eq : D.maskRed (D.M*p+D.M)=D.R p D.M ∧ D.M*p+D.M ≤ 2*D.M := by
    rcases (show p=0 ∨ p=1 by omega) with rfl|rfl <;>
      simp only [Machine.maskRed,Machine.R,Machine.M,Nat.mul_zero,Nat.mul_one] <;> omega
  have g := bar_run D _ eq.2
  have := D.large
  have := D.length p D.M
  rwa [prev,if_neg (by omega),eq.1,show D.M*p+D.M - D.R p D.M = D.S p D.M by omega] at g

theorem aligned (D : Machine) (k : Nat) :
    D.R (k+1) D.M = D.U+3*(D.x*k)+4 ∧
    D.S (k+1) D.M = D.V+3*(D.y*k)+1 := by
  have := D.pos;have := D.pos'
  unfold Machine.R Machine.S Machine.M Machine.U Machine.V
  simp only [Nat.mul_succ,Nat.mul_assoc];omega

theorem only_rival (hk : 0<k) (f : Run D (D.R (k+1) D.M) (D.S (k+1) D.M) u) :
    u = .hand D.M ∨ (u = .dead ∧ openPair D.A D.B D.x D.y k) := by
  have h := f.sound
  have len := D.length (k+1) D.M
  have large := D.large
  have late : 2*D.M < D.R (k+1) D.M+D.S (k+1) D.M := by
    rw [len,Nat.mul_succ]
    have : D.M ≤ D.M*k := Nat.le_mul_of_pos_right _ hk
    omega
  have a := (aligned D k).1
  have b := (aligned D k).2
  clear f
  cases u with
  | source | shade | feed => simp only [Match] at h;omega
  | hand t =>
    obtain ⟨ht,z,p,o,q⟩ := h
    rw [o,q,D.length] at len
    by_cases e : p≤k+1
    · have := Nat.mul_le_mul_left D.M e
      left;rw [show t=D.M by omega]
    have := Nat.mul_le_mul_left D.M (show (k+1)+1≤p by omega)
    rw [Nat.mul_succ] at this;omega
  | loc | finish => obtain ⟨_,_,_,_,_⟩ := h;omega
  | one s e | two s e =>
    obtain ⟨_,_,_,r,s⟩ := h
    cases e <;> simp only [red,blue,if_true,Bool.false_eq_true,if_false] at r s <;> omega
  | dead =>
    obtain ⟨i,j,z,m,n⟩ := h
    right;refine ⟨rfl,?_⟩
    rw [show i=D.x*k by omega,show j=D.y*k by omega] at z;exact z

theorem isolation (D : Machine) (k : Nat) (hk : 0<k) :
    Alone D (D.R (k+1) D.M) (D.S (k+1) D.M) (.hand D.M) ↔ clock D.A D.B D.x D.y∣k := by
  rw [← clock_iff D.side]
  constructor
  · intro h comp
    have e := dead_run (D:=D) comp
    rw [← (aligned D k).1,← (aligned D k).2] at e
    cases h.2 _ e
  · intro z
    have := D.large
    refine ⟨hand_run D _ (by omega) (Nat.le_refl _),?_⟩
    intro v h
    rcases only_rival hk h with w|w
    · exact w
    exact False.elim (z w.2)

def Machine.size (D : Machine) := D.M*(clock D.A D.B D.x D.y + 2)

theorem first (h : Alone D i j (.hand D.M)) : D.size ≤ i+j := by
  obtain ⟨_,_,p,rfl,rfl⟩ := h.1.sound
  by_cases b : p≤1
  · cases h.2 _ (mask_run D p b)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show p≠0 by omega)
  have hd := (isolation D k (by omega)).mp h
  have le := Nat.le_of_dvd (by omega) hd
  rw [D.length, ← Nat.mul_succ]
  exact Nat.mul_le_mul_left _ (by omega : clock D.A D.B D.x D.y+2≤k.succ+1)

end ILR.Joint.Bridge
