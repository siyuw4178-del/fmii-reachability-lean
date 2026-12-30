import ILR.Bounds.Residue

namespace ILR.Joint
variable {a b c d r s x y i j k l n m D P B : Nat}

def period : Nat → Nat
  | 0 => 1
  | h+1 => (period h).lcm (h+1)

theorem period_pos (h : Nat) : 0 < period h := by
  induction h with
  | zero => decide
  | succ h ih =>
    rw [period]
    exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))

theorem period_dvd {w h : Nat} (hw : 0 < w) (le : w ≤ h) : w ∣ period h := by
  induction h with
  | zero => omega
  | succ h ih =>
    rw [period]
    by_cases eq : w=h+1
    · rw [eq]; exact Nat.dvd_lcm_right _ _
    exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_lcm_left _ _)

theorem det_dvd (hu : a+b ≤ n) (hv : c+d ≤ n) (hp : 0 < det a b c d) :
    det a b c d ∣ (period (n*n) : Int) := by
  have hf := Nat.mul_le_mul (show a≤n by omega) (show d≤n by omega)
  have hx : det a b c d ≤ (n*n:Nat) := by
    unfold det
    rw [← Int.ofNat_mul,← Int.ofNat_mul]
    omega
  have eq := Int.toNat_of_nonneg (show 0 ≤ det a b c d by omega)
  have hv := period_dvd (w := (det a b c d).toNat) (h := n*n) (by omega) (by omega)
  exact eq ▸ Int.ofNat_dvd.mpr hv

theorem Signature.one (sig : Signature n (n*B) (period (n*n)) x y i j)
    (hr : r+s ≤ B) (hu : a+b ≤ n) (hp : 0 < a+b) :
    Hit1 r s a b x y ↔ Hit1 r s a b i j := by
  by_cases h : 0<a
  · have e : 0 < det a b 0 1 := by simpa [det] using h
    have v : 0+1 ≤ n := by omega
    rw [one_red h,one_red h]
    exact and_congr (sig.two hr hu v e (det_dvd hu v e)) (sig.zero hr (by omega) (by omega))
  have hb : 0 < b := by omega
  have e : 0 < det 1 0 a b := by simpa [det] using hb
  have v : 1+0 ≤ n := by omega
  rw [one_blue hb,one_blue hb]
  exact and_congr (sig.two hr v hu e (det_dvd v hu e)) (sig.zero hr (by omega) (by omega))

theorem Signature.base (sig : Signature n (n*B) P x y i j)
    (hn : 0<n) (hr : x+y ≤ B) : x=i ∧ y=j := by
  have hx := sig.zero (α:=1) (β:=0) hr (by omega) (by omega)
  have hy := sig.zero (α:=0) (β:=1) hr (by omega) (by omega)
  simp [form] at hx hy
  omega

/-- A point lies in a zero-, one-, or two-period patch wholly inside
    the end-point set F. Different points may use different patches. -/
inductive Patch (n B : Nat) (F : Nat → Nat → Prop) (x y : Nat) : Prop where
  | base : x+y ≤ B → F x y → Patch n B F x y
  | one {r s a b} : r+s ≤ B → a+b ≤ n → 0 < a+b →
      Hit1 r s a b x y → (∀ k, F (r+a*k) (s+b*k)) → Patch n B F x y
  | two {r s a b c d} : r+s ≤ B → a+b ≤ n → c+d ≤ n → 0 < det a b c d →
      Hit2 r s a b c d x y → (∀ k l, F (r+a*k+c*l) (s+b*k+d*l)) → Patch n B F x y

theorem Patch.move {F : Nat → Nat → Prop} (e : Patch n B F x y) (hn : 0<n)
    (sig : Signature n (n*B) (period (n*n)) x y i j) : F i j := by
  cases e with
  | base h w =>
    obtain ⟨rfl,rfl⟩ := sig.base hn h
    exact w
  | one h hu hp hit lift =>
    obtain ⟨k,rfl,rfl⟩ := (sig.one h hu hp).mp hit
    exact lift k
  | two h hu hv hp hit lift =>
    obtain ⟨k,l,rfl,rfl⟩ := (sig.two h hu hv hp (det_dvd hu hv hp)).mp hit
    exact lift k l

def Covered (G : Graph n) (U : InputSupport n) (B : Nat) := ∀ x y v,
  InputWalk G U x y v → Patch n B (fun i j => InputWalk G U i j v) x y

theorem Covered.invariant {G : Graph n} {U : InputSupport n} (h : Covered G U B) (hn : 0<n) :
    Invariant G U (n*B) (period (n*n)) :=
  fun _ _ _ _ sig _ => ⟨fun w => (h _ _ _ w).move hn sig, fun w => (h _ _ _ w).move hn sig.symm⟩

def cap (n B : Nat) := horizon n (n*B+2*n+1) (period (n*n))

theorem covered_bound {G : Graph n} {A : Inputs n m} (hn : 0<n)
    (h : ∀ r, Covered G (A r) B) (hr : LocallyReachable G A) : IsReachableIn G A (cap n B) :=
  bound hn (period_pos _) (Nat.lt_succ_self _) (fun r => (h r).invariant hn) hr

end ILR.Joint
