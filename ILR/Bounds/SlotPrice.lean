import ILR.Bounds.FeeArray

namespace ILR.Joint.Slots
open Free Spectrum Volume Fees
variable {a b c d i j k l n m x y r s t p q Y : Nat} {A B : Row}
  {L S U V : List Nat} {u v : Nat × Nat} {R : Row}

/-- One real slot of a given row; no assumption that other rows have the
    same labels or that every opposite endpoint has to contribute. -/
def Witness (n Y : Nat) (u v : Nat × Nat) (p : Nat) : Prop :=
  let d := (wedge u v).toNat
  n<p ∧ Prime p ∧ p∣d ∧ 0<d ∧ d≤n*n ∧ d≤Y

theorem unique (a : Witness n Y u v p) (b : Witness n Y u v q) : p=q :=
  exclusive a.2.1 a.1 a.2.2.1 b.2.1 b.1 b.2.2.1 a.2.2.2.1 a.2.2.2.2.1

theorem erase_coord (f : Nat × Nat → Nat) (h : v∈B) :
    coord f B = f v + coord f (B.erase v) :=
  by
    induction B with
    | nil => contradiction
    | cons a B ih =>
      by_cases e : a=v
      · subst a;simp [coord]
      have t := ih ((List.mem_cons.mp h).resolve_left (Ne.symm e))
      have z : (a==v) = false := by simp [e]
      simp [coord,List.erase,z] at *
      omega

def rebates (k : Nat) := coord (fun v => k-v.2)

/-- U is any list containing each affordable candidate once or more.
    Distinct prime labels in this single row cannot use the same (y,b);
    the rebate is charged just once even if B has duplicate endpoints. -/
theorem row_price (k : Nat) (nd : L.Nodup)
    (h : ∀ p∈L, ∃ v∈B, Witness n Y u v p ∧ (v.2<k → v∈R)) :
    L.length ≤ B.length ∧ k*L.length ≤ Yc B + rebates k R := by
  induction L generalizing B R with
  | nil => simp
  | cons p L ih =>
    obtain ⟨ne,z⟩ := List.nodup_cons.mp nd
    obtain ⟨v,f,w,g⟩ := h p List.mem_cons_self
    have step : ∀ q∈L, ∃ a∈B.erase v, Witness n Y u a q ∧
        (a.2<k → a∈R.erase v) := by
      intro q l
      obtain ⟨a,b,i,j⟩ := h q (List.mem_cons_of_mem _ l)
      have neq : a≠v := by
        intro e;subst a;have := unique w i
        exact ne (this.symm ▸ l)
      exact ⟨a,(List.mem_erase_of_ne neq).mpr b,i,
        fun e => (List.mem_erase_of_ne neq).mpr (j e)⟩
    obtain ⟨hl,hw⟩ := ih z step
    rw [List.length_erase_of_mem f] at hl
    have pos := List.length_pos_of_mem f
    have add : Yc B = v.2 + Yc (B.erase v) := erase_coord Prod.snd f
    rw [List.length_cons,Nat.mul_succ,add]
    by_cases e : v∈R
    · have split : rebates k R = k-v.2 + rebates k (R.erase v) :=
        erase_coord (fun a => k-a.2) e
      omega
    rw [List.erase_of_not_mem e] at hw
    have ge : k≤v.2 := Nat.le_of_not_lt (fun a => e (g a))
    omega

def passes (n Y : Nat) (U : List Nat) (d : Nat) : Bool :=
  decide (n<d ∧ d≤Y) && U.all (fun q => decide (¬q∣d ∨ n*q<d))

theorem passes_ok (w : Witness n Y u v p) (size : ∀ q∈U, q≤n) :
    passes n Y U ((wedge u v).toNat) := by
  obtain ⟨g,pr,dv,h,_,top⟩ := w
  have := Nat.le_of_dvd h dv
  simp only [passes,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  refine ⟨⟨by omega,top⟩,?_⟩
  intro q e
  by_cases z : q∣(wedge u v).toNat
  · right
    have lo : 1≤q := Nat.pos_of_dvd_of_pos z h
    have a := paid_hit h pr g dv (x:=q-1)
      (by have:=size q e;omega) (by rwa [Nat.sub_add_cancel lo])
    have t : n*q = n*(q-1)+n := by
      rw [←Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel lo]
    omega
  exact .inl z

end ILR.Joint.Slots
