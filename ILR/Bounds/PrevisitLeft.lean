import ILR.Bounds.PrevisitLate

namespace ILR.Joint.Previsit
open Free Spectrum
open Bridge (Slot red blue shade_len mstep lcmList list_spec list_pos slots slots_len
  front front_zero front_bound aligned_prefix residual color_step front_step)
open Direct (addR addL scaleR scaleL)
variable {a b c d i j k l n m x y r s t p q z h : Nat} {A B : Row} {L : List Nat}

namespace Rig
variable {F : Rig} {u v : Node}
theorem left_choice (h : (a,b)∈F.A) (i0 : i<a+b) :
    ∃ k, F.late≤k ∧ k%(a+b)=i ∧
      ∀ p∈F.labels, 0<det (F.u p).1 (F.u p).2 a b →
        (p:Int)∣det (front a b k) (k-front a b k) (F.v p).1 (F.v p).2 := by
  let D := fun p => if 0<det (F.u p).1 (F.u p).2 a b then
    det a b (F.v p).1 (F.v p).2 else 0
  let H := fun p => det (front a b i) (i-front a b i) (F.v p).1 (F.v p).2
  have positive (p : Nat) (w : p∈F.labels) : 0<det a b (F.v p).1 (F.v p).2 :=
    cut_increasing (lpos h) (F.fuel p w).2.2.V (F.side.1 _ h) (F.fuel p w).2.2.right
  have cert (p : Nat) (w : p∈F.labels) : D p=0 ∨ Prime p ∧ 0<D p ∧ ¬(p:Int)∣D p := by
    unfold D
    split
    next e => exact .inr ⟨(F.fuel _ w).2.2.pr,positive p w,F.choose p w (a,b) h e⟩
    exact .inl rfl
  obtain ⟨r,r0,_,clear⟩ := F.valid.mix (fun _ => 0) D H cert F.late
  have m := lpos h
  have l := Nat.le_mul_of_pos_left r m
  have j : (i+(a+b)*r)%(a+b)=i := by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt i0]
  refine ⟨i+(a+b)*r,by omega,j,?_⟩
  intro p w e
  have f := front_shift m i r
  have b0 := front_bound m i
  rw [f,show i+(a+b)*r-(front a b i+a*r)=i-front a b i+b*r by rw [Nat.add_mul];omega,
    addL,scaleL,Int.add_comm]
  have z := clear p w
  unfold D at z
  rw [if_pos e] at z
  exact z (Int.ne_of_gt (positive p w))

theorem compare (h : (a,b)∈F.A) (u : (c,d)∈F.A) (big : F.late≤k)
    (f : front a b k≤front c d k) :
    (a,b)=(c,d) ∨ 0<det c d a b := by
  by_cases e : det a b c d=0
  · exact .inl (F.sep _ h _ u e)
  have z := reverse_det a b c d
  by_cases g : 0<det a b c d
  · have := lead g (lenA h) (lenA u) (hot big).2
    omega
  exact .inr (by omega)

theorem left_alone (h : (a,b)∈F.A) (i0 : i<a+b) :
    F.Addressed (.left a b i) := by
  obtain ⟨k,large,slot,clear⟩ := left_choice h i0
  have k0 := (hot large).1
  have t := over h large
  have s := left_run h k
  rw [slot] at s
  refine ⟨_,_,by omega,s,?_⟩
  intro v e
  rcases late_cases k0 e with ⟨_,f,_,_⟩|⟨q,_,_,f⟩|⟨c,d,w,m,f⟩|early|⟨p,l,w,m,d,no⟩
  · rw [hand] at f;omega
  · rw [clock] at f
    have := F.offset_bound q k;omega
  · rcases compare h w large (by omega) with eq|higher
    · cases eq;rw [m,slot]
    have := lead higher (lenA w) (lenA h) (hot large).2
    omega
  · omega
  have same : l=front a b k := by omega
  subst l
  have u : ((F.u p).1,(F.u p).2)∈F.A := (F.fuel p w).1
  rcases compare h u large (Nat.le_of_lt d) with eq|higher
  · have a0 := congrArg Prod.fst eq
    have b0 := congrArg Prod.snd eq
    dsimp only at a0 b0
    rw [←a0,←b0] at d
    omega
  exact False.elim (no (clear p w higher))

/-- Exact characterization of the initial hit of the chosen hand origin. -/
theorem goal_time (F : Rig) :
    (∃ r, F.Alone (F.L+2+F.M*(Nat.lcm F.P F.Q)) r goal) ∧
    (∀ t r, F.Alone t r goal → F.L+2+F.M*(Nat.lcm F.P F.Q)≤t) :=
  ⟨⟨_,F.first⟩,fun _ _ h => first_lower h⟩

end Rig
end ILR.Joint.Previsit
