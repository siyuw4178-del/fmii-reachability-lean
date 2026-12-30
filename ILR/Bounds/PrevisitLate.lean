import ILR.Bounds.PrevisitPoint

namespace ILR.Joint.Previsit
open Free Spectrum
open Bridge (Slot red blue shade_len mstep lcmList list_spec list_pos slots slots_len
  front front_zero front_bound aligned_prefix residual color_step front_step)
open Direct (addR addL scaleR scaleL)
variable {a b c d i j k l n m x y r s t p q z h : Nat} {A B : Row} {L : List Nat}

namespace Rig
variable {F : Rig} {u v : Node}
def cut (F : Rig) := F.W+F.M
def late (F : Rig) := 1+(F.cut+3)*(F.cut*F.cut)
theorem hot (h : F.late≤k) : 0<k ∧ (F.cut+3)*(F.cut*F.cut)≤k := by
  unfold late at h;omega
theorem lenA (w : (a,b)∈F.A) : a+b≤F.cut := by
  have := Tail.fits w
  unfold cut W;omega
theorem lenM (F : Rig) : F.x+F.y≤F.cut := by unfold cut M;omega
theorem over (w : (a,b)∈F.A) (g : F.late≤k) : F.R k+2 < front a b k :=
  lead (F.side.1 _ w) (lenA w) F.lenM (hot g).2

theorem first_lower (h : F.Alone t r goal) :
    F.L+2+F.M*(Nat.lcm F.P F.Q)≤t := by
  have g := h.1.sound
  change F.Hit t r (.pulse 1 0 0) at g
  obtain ⟨_,k,e,f,_,z⟩ := g
  have eq := Nat.div_add_mod k F.M
  have a : F.M*(k/F.M)=k := by omega
  have l := (F.goal_iff (k/F.M)).mp (by rw [a,←e,←f];exact h)
  have d := Nat.le_of_dvd l.1 (Nat.lcm_dvd l.2.1 l.2.2)
  have := Nat.mul_le_mul_left F.M d
  omega

theorem first (F : Rig) : F.Alone (F.L+2+F.M*(Nat.lcm F.P F.Q))
    (F.clock 1 (F.M*(Nat.lcm F.P F.Q))) goal :=
  (F.goal_iff _).mpr ⟨Tail.Thin.lcm_pos F.Ppos F.Qpos,
    Nat.dvd_lcm_left _ _,Nat.dvd_lcm_right _ _⟩

/-- A clock/gate path at a fixed phase is protected from every bridge by
a separate affine congruence on the whole-lap count. -/
theorem clock_right (_g : t<F.M) (d0 : z≤2)
    (e : k=F.M*h+t) (f : F.L+(F.x*h+min F.x t)+z=F.L+2+r) (r0 : r≤k) :
    det r (k-r) c d =
       det F.x F.y c d*h +
        (det (min F.x t+z) (t-min F.x t+2-z) c d-det 2 0 c d) := by
  unfold M at e
  rw [Nat.add_mul] at e
  rw [←scaleL,show ∀ a b c : Int, a+(b-c)=a+b-c by intros;omega,
    ←addL,←Int.add_sub_cancel (det _ _ _ _ ) (det 2 0 c d)]
  apply congrArg (fun x => x-det 2 0 c d)
  rw [←addL]
  congr 1 <;> omega

theorem clock_choice (h : q∈F.slotsQ) (i0 : i<q) (t0 : t<F.M) :
    ∃ k, F.late≤k ∧ F.phase q k=.pulse q i t ∧
      (∀ j∈F.slotsQ, F.clock j k=F.clock q k → j=q) ∧
      ∀ p∈F.labels, ∀ l≤k, F.clock q k=F.L+2+l →
        (p:Int)∣det l (k-l) (F.v p).1 (F.v p).2 := by
  obtain ⟨A,a0,others⟩ := policies h i0 t
  let z := F.gain q i t
  let D := fun p => det F.x F.y (F.v p).1 (F.v p).2
  let H := fun p => det (min F.x t+z) (t-min F.x t+2-z) (F.v p).1 (F.v p).2 -
    det 2 0 (F.v p).1 (F.v p).2
  have cert (p : Nat) (e : p∈F.labels) : D p=0 ∨ Prime p ∧ 0<D p ∧ ¬(p:Int)∣D p := by
    have := (F.fuel _ e).2.2
    exact .inr ⟨this.pr,this.right,this.active⟩
  obtain ⟨r,r0,eq,clear⟩ := F.valid.mix A D H cert F.late
  have target : r%q=i := by
    rcases List.mem_cons.mp h with b|b
    · subst q;rw [Nat.mod_one];omega
    have := F.strong _ b
    exact (eq q b).trans (a0 (by omega))
  have div := phase_div t0 r
  have z0 : z≤2 := by
    have c := (F.offset_bound q (F.M*r+t)).1
    rw [offset,div.1,div.2,target] at c
    exact c
  refine ⟨F.M*r+t,by have := Nat.le_mul_of_pos_left r F.Mpos;omega,?_,?_,?_⟩
  · rw [phase,div.1,div.2,target]
  · intro j w e
    rw [clock_eq t0,clock_eq t0,target] at e
    by_cases f : j=q
    · exact f
    exfalso
    apply others j w f
    have step : r%j=A j%j := by
      rcases List.mem_cons.mp w with rfl|v
      · simp [Nat.mod_one]
      exact eq _ v
    rw [←step];omega
  intro p g l l0 e
  rw [clock_eq t0,target] at e
  rw [clock_right t0 z0 rfl e l0]
  exact clear _ g (Int.ne_of_gt (F.fuel _ g).2.2.right)

theorem clock_alone (h : q∈F.slotsQ) (i0 : i<q) (t0 : t<F.M) :
    F.Addressed (.pulse q i t) := by
  by_cases hg : q=1 ∧ t=0
  · have eq : i=0 := by omega
    rw [hg.1,hg.2,eq]
    exact ⟨_,_,by omega,F.first⟩
  obtain ⟨k,large,phase0,unique,clear⟩ := clock_choice h i0 t0
  have k0 := (hot large).1
  have z := F.offset_bound q k
  have clock0 : F.clock q k=F.L+F.R k+F.offset q k := rfl
  refine ⟨F.L+2+k,F.clock q k,by omega,by rw [←phase0];exact pulse h k,?_⟩
  intro v e
  rcases late_cases k0 e with ⟨_,f,zero,_⟩|⟨j,w,u,m⟩|⟨a,b,w,_,m⟩|early|⟨p,l,w,m,d,no⟩
  · rw [hand] at f
    have eq := z.2.mp (by omega)
    unfold phase at phase0
    injection phase0 with r s
    omega
  · rw [u,unique _ w m.symm,phase0]
  · have := over w large;omega
  · omega
  have g := front_bound (F.fuel _ w).2.2.U k
  exact False.elim (no (clear p w l (by omega) m))

end Rig
end ILR.Joint.Previsit
