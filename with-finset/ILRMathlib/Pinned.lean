import ILRMathlib.SerialComparison
import ILR.Bounds.RootShift

namespace ILR.FMII.System
open ILR.Joint.Rooted ILR.Joint.Bridge ILR.Joint.Residue
variable {n : Nat}

/-- Exactly one input, only one colour, with value one at the new root. -/
def Pinned (A : System (n+1) 1) :=
  (∀ v r, A.B₁ v r = if v=0 then 1 else 0) ∧ (∀ v r, A.B₂ v r = 0)

noncomputable def addRoot (A : System n 1) : System (n+1) 1 :=
  fromGraph (net A.graph (A.inputs 0)) (ILR.Joint.Rooted.ports n)

theorem is_pin (A : System n 1) : Pinned A.addRoot := by
  constructor
  · intro v r
    by_cases e : v=0
    · subst v;rw [if_pos rfl];rfl
    rw [if_neg e]
    have h : (ILR.Joint.Rooted.ports n r).red v=false := by simp [ILR.Joint.Rooted.ports,pin,single,e]
    change (if (ILR.Joint.Rooted.ports n r).red v then (1:ℝ) else 0) = 0
    rw [h];rfl
  intro v r
  rfl

theorem pinned_cone (A : System n 1) (hn : 0<n) (t : Nat) (ht : 0<t) :
    A.addRoot.coneFull (t+1) ↔ A.coneFull t := by
  unfold addRoot
  rw [fromGraph_cone_iff _ _ (by omega),A.cone_iff t ht,shift hn]

theorem pinned_shift (A : System n 1) (hn : 0<n) (hr : A.LocallyReachable) :
    ∃ h : A.addRoot.LocallyReachable, A.addRoot.lri h=A.lri hr+1 := by
  obtain ⟨hp,hc⟩ := A.lri_spec hr
  have h := (A.pinned_cone hn _ hp).mpr hc
  have u : A.addRoot.LocallyReachable := ⟨_,Nat.succ_pos _,h⟩
  refine ⟨u,Nat.le_antisymm (A.addRoot.lri_min u _ (Nat.succ_pos _) h) ?_⟩
  obtain ⟨l,b⟩ := A.addRoot.lri_spec u
  have g := (fromGraph_cone_iff _ _ l).mp (show (fromGraph _ _).coneFull _ from b)
  have y := ILR.Joint.Rooted.reverse hn g
  have c : (fun _ : Fin 1 => A.inputs 0)=A.inputs :=
    funext fun v => congrArg A.inputs (Fin.ext (by omega : (0 : Fin 1).val=v.val))
  rw [c] at y
  have w := A.lri_min hr _ y.1 ((A.cone_iff _ y.1).mpr y)
  omega

theorem pinned_extreme (hn : 0<n) :
    ∃ (A : System (n+1) 1) (hr : A.LocallyReachable), Pinned A ∧ A.lri hr = oneWorst n+1 := by
  obtain ⟨B,hb,eq⟩ := one_attained hn
  obtain ⟨ha,v⟩ := B.pinned_shift hn hb
  exact ⟨B.addRoot,ha,B.is_pin,by rw [v,eq]⟩

theorem pinned_super (hn : threshold 8 ≤ (n+26)/220) :
    ∃ (A : System (n+1) 1) (hr : A.LocallyReachable), Pinned A ∧
      2^(gain ((n+26)/220)*((n+26)/220)/576) < A.lri hr := by
  have : 20≤threshold 8 := by decide
  obtain ⟨B,hb,f⟩ := single_super hn
  obtain ⟨ha,v⟩ := B.pinned_shift (by omega) hb
  exact ⟨B.addRoot,ha,B.is_pin,by omega⟩

end ILR.FMII.System