import ILR.Bounds.FeeThreshold

namespace ILR.Joint.Fees
open Free Spectrum Volume
variable {a b c d i j k l n m x y r s t p q Y : Nat} {A B : Row}
  {L S U V : List Nat} {f : Nat → Nat}

/-- f(d)=e_d-1; the small cofactor e_d need not be prime. -/
def Eligible (n : Nat) (f : Nat → Nat) (S : List Nat) : Prop :=
  ∀ d∈S, f d+1≤n ∧ f d+1∣d

theorem paid_hit (h : 0<d) (pr : Prime p) (g : n<p)
    (dv : p∣d) (lt : x+1≤n) (ee : x+1∣d) :
    p+x+n*x ≤ d := by
  have ne : ¬p∣x+1 := by
    intro q;have := Nat.le_of_dvd (Nat.succ_pos _) q;omega
  obtain ⟨t,rfl⟩ := ee
  have v : p∣t := strip pr ne dv
  have pt : 0<t := Nat.pos_of_dvd_of_pos (Nat.dvd_mul_left _ _) h
  have a := Nat.mul_le_mul_left (x+1) (Nat.le_of_dvd pt v)
  have b := Nat.mul_le_mul_right x (show n+1≤p by omega)
  rw [Nat.succ_mul x p,Nat.mul_comm x p] at a
  rw [Nat.succ_mul] at b
  omega

theorem floor_sum (h : Eligible n f S) (l : ∀ d∈S, 0<d) :
    S.length + (S.map f).sum ≤ S.sum := by
  induction S with
  | nil => simp
  | cons d S ih =>
    have := ih (fun _ e => h _ (List.mem_cons_of_mem _ e))
      (fun _ e => l _ (List.mem_cons_of_mem _ e))
    have := Nat.le_of_dvd (l d List.mem_cons_self) (h _ List.mem_cons_self).2
    rw [List.length_cons,List.map_cons,List.sum_cons,List.sum_cons];omega

theorem weighted (k : Nat) (h : L.Nodup) (cap : ∀ d∈S, 0<d ∧ d≤n*n)
    (ok : ∀ p∈L, Hit n Y S p) (small : Eligible n f S) :
    L.sum + S.length + (S.map f).sum + n*(k*L.length) ≤
    S.sum + L.length + n*deficit k (S.map f) := by
  induction L generalizing S with
  | nil =>
    have := floor_sum small (fun _ e => (cap _ e).1)
    simp only [List.sum_nil,List.length_nil,Nat.mul_zero,Nat.zero_add,Nat.add_zero]
    exact Nat.le_trans this (Nat.le_add_right _ _)
  | cons p L ih =>
    obtain ⟨z,nd⟩ := List.nodup_cons.mp h
    obtain ⟨hr,pr,d,mem,_,dv⟩ := ok p List.mem_cons_self
    obtain ⟨pos,sm⟩ := cap _ mem
    have w : ∀ q∈L, Hit n Y (S.erase d) q := by
      intro q e
      obtain ⟨tr,qr,b,u,v,ev⟩ := ok q (List.mem_cons_of_mem _ e)
      have ne : b≠d := by
        intro eq;subst b
        have eq := exclusive pr hr dv qr tr ev pos sm
        exact z (eq.symm ▸ e)
      exact ⟨tr,qr,b,(List.mem_erase_of_ne ne).mpr u,v,ev⟩
    have g := ih nd (fun _ e => cap _ (List.mem_of_mem_erase e)) w
      (fun _ e => small _ (List.mem_of_mem_erase e))
    have price := paid_hit pos pr hr dv (small d mem).1 (small d mem).2
    have cmp := Nat.mul_le_mul_left n (show k≤f d+(k-f d) by omega)
    rw [Nat.mul_add] at cmp
    have cut : deficit k (S.map f) = (k-f d) + deficit k ((S.erase d).map f) := by
      simp only [deficit,List.map_map]
      exact split_fee _ mem
    have := remove_sum mem
    have := List.length_pos_of_mem mem
    rw [List.length_erase_of_mem mem] at g
    rw [List.sum_cons,List.length_cons,Nat.mul_succ,Nat.mul_add n,cut,Nat.mul_add n (k-f d),
      split_fee f mem];omega

/-- All declared charges are paid. The r actual witnesses pay an extra n per
    unit of charge. Even the cheapest possible choice of r slots must work. -/
theorem sorted_bound (h : L.Nodup) (cap : ∀ d∈S, 0<d ∧ d≤n*n)
    (ok : ∀ p∈L, Hit n Y S p) (small : Eligible n f S) :
    L.sum + S.length + (S.map f).sum + n*smallest L.length (S.map f) ≤
    S.sum + L.length := by
  obtain ⟨k,l⟩ := threshold (S:=S.map f) (r:=L.length)
    (by rw [List.length_map];exact (label_sum h cap ok).1)
  have z := weighted k h cap ok small
  rw [←l,Nat.mul_add] at z
  omega

end ILR.Joint.Fees
