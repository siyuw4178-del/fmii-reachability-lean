import ILR.Bounds.SuperPay

namespace ILR.Joint.Volume
open Free Spectrum
variable {a b c d i j k l n m x y r s t p q Y : Nat} {A B : Row} {L S : List Nat}

theorem exclusive (pr : Prime p) (hr : n<p) (dv : p∣d)
    (qr : Prime q) (tr : n<q) (ev : q∣d) (pos : 0<d) (sm : d≤n*n) : p=q := by
  by_cases h : p∣q
  · rcases qr.2 p h with f|f
    · have := pr.1;omega
    exact f
  obtain ⟨u,e⟩ := ev
  have g : p∣u := strip pr h (by rwa [←e])
  have pu : 0<u := Nat.pos_of_dvd_of_pos (by rw [e];exact Nat.dvd_mul_left _ _) pos
  have uu := Nat.le_of_dvd pu g
  have t := Nat.mul_le_mul (show n+1≤q by omega) (show n+1≤u by omega)
  rw [Nat.succ_mul,Nat.mul_succ] at t
  omega

theorem remove_sum (h : d∈L) : (L.erase d).sum+d=L.sum := by
  induction L with
  | nil => contradiction
  | cons a L ih =>
    by_cases e : a=d
    · subst a;simp [Nat.add_comm]
    have := ih ((List.mem_cons.mp h).resolve_left (Ne.symm e))
    have g : (a==d) = false := by simp [e]
    simp [List.erase,g];omega

/-- A distinct prime >n has an exclusive witness determinant, even when
    different cells of the array happen to have the same determinant. -/
theorem label_sum (h : L.Nodup) (cap : ∀ d∈S, 0<d ∧ d≤n*n)
    (ok : ∀ p∈L, Hit n Y S p) :
    L.length≤S.length ∧ L.sum + S.length ≤ S.sum + L.length := by
  induction L generalizing S with
  | nil =>
    simp only [List.length_nil,List.sum_nil,Nat.zero_add,Nat.add_zero,Nat.zero_le,true_and]
    clear ok
    induction S with
    | nil => simp
    | cons d S ih =>
      have := ih (fun _ e => cap _ (List.mem_cons_of_mem _ e))
      have pos := (cap _ List.mem_cons_self).1
      rw [List.length_cons,List.sum_cons];omega
  | cons p L ih =>
    obtain ⟨z,nd⟩ := List.nodup_cons.mp h
    obtain ⟨hr,pr,d,mem,_,dv⟩ := ok p List.mem_cons_self
    obtain ⟨pos,sm⟩ := cap _ mem
    have f : ∀ q∈L, Hit n Y (S.erase d) q := by
      intro q e
      obtain ⟨tr,qr,b,u,v,ev⟩ := ok q (List.mem_cons_of_mem _ e)
      have ne : b≠d := by
        intro eq;subst b
        have eq := exclusive pr hr dv qr tr ev pos sm
        exact z (eq.symm ▸ e)
      exact ⟨tr,qr,b,(List.mem_erase_of_ne ne).mpr u,v,ev⟩
    have g := ih nd (fun _ e => cap _ (List.mem_of_mem_erase e)) f
    have := remove_sum mem
    have b := Nat.le_of_dvd pos dv
    have := List.length_pos_of_mem mem
    rw [List.length_erase_of_mem mem] at g
    rw [List.sum_cons,List.length_cons];omega

theorem pair_positive (h : p∈hits n Y (allDets A B))
    (sz : mass A+mass B≤n) (s : Side x y A B) :
    ∃ u∈A, ∃ v∈B, 0<u.2 ∧ 0<v.1 ∧ (wedge u v).toNat ≤ Y ∧ p∣(wedge u v).toNat := by
  obtain ⟨hr,pr,d,mem,z,dv⟩ := (valid_hit h).1
  have pos := det_positive s _ mem
  obtain ⟨u,a,w⟩ := List.mem_flatMap.mp mem
  obtain ⟨v,b,rfl⟩ := List.mem_map.mp w
  have ua : u.1+u.2≤mass A := mass_ge a
  have vb : v.1+v.2≤mass B := mass_ge b
  have f : 0<u.2 ∧ 0<v.1 := by
    apply Classical.byContradiction
    intro g
    have l : u.2*v.1=0 := by
      by_cases q : u.2=0
      · simp [q]
      rw [show v.1=0 by omega,Nat.mul_zero]
    simp only [det,←Int.ofNat_mul,l,Int.ofNat_zero,Int.sub_zero,Int.toNat_ofNat] at dv pos
    have up : 0<u.1 := Nat.pos_of_dvd_of_pos (Nat.dvd_mul_right _ _) pos
    have vp : 0<v.2 := Nat.pos_of_dvd_of_pos (Nat.dvd_mul_left _ _) pos
    have ne : ¬p∣u.1 := fun e => by have:=Nat.le_of_dvd up e;omega
    have := Nat.le_of_dvd vp (strip pr ne dv);omega
  exact ⟨u,a,v,b,f.1,f.2,z,dv⟩

end ILR.Joint.Volume
