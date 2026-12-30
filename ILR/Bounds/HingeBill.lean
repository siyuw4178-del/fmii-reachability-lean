import ILR.Bounds.HingeBook
/-! Where the cut is steep, all small charges are products of short
integers. Two copies of a linear lcm suffice even if factors overlap. -/
namespace ILR.Joint.Hinge
open Free Reinvest Fusion
variable {a b c d i j k l m n p q r s t x y z h K Q D R L P : Nat}
  {A B C E M A' B' M' : Row} {G : Graph n} {u v w : Fin n} {S S' T : List (Fin n)}
open Bridge (square cube cut_floor cut_pos absolute absolute_bound largeRow big_cost row_charge)
open Kink.Thin (x_pos y_pos axis)
open Direct (bits mulbits powUp changePow doublePow)


theorem short_fee (width : Routed x y M) (steep : k+1<mark x y) (hx : 0<x)
    (ok : Proper M) (p : Nat×Nat) (hp : p∈M) (e : p.1≤k) :
    p.2 ∣ period (3*k)*period (3*k) := by
  rcases width p hp with ⟨r,s,a,b,d⟩|f
  · have z := (ok p hp).1
    rw [d] at z ⊢
    have h : 0<r ∧ 0<s := by
      by_cases h : r=0
      · rw [h,Nat.zero_mul] at z;omega
      by_cases v : s=0
      · rw [v,Nat.mul_zero] at z;omega
      omega
    exact Nat.mul_dvd_mul (period_dvd h.1 (by omega)) (period_dvd h.2 (by omega))
  have u : y/x≤k := by
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hx,Nat.succ_mul,Nat.mul_comm k]
    have := Nat.mul_le_mul_left x e
    have := f.1
    omega
  unfold mark at steep
  omega

def direct (L k : Nat) := (L*L)^(L/(k+1))*(period (3*k)*period (3*k))

theorem slopes (l : weight M ≤ L) (lp : 0<L) (ok : Proper M)
    (fee : ∀p∈M,p.1≤k → p.2 ∣ period (3*k)*period (3*k)) :
    ∃N,0<N ∧ N≤direct L k ∧ ∀p∈M,p.2∣N := by
  suffices ∃ N j : Nat, 0<N ∧ j*(k+1) ≤ weight M ∧ N≤(L*L)^j ∧
       ∀ p∈M,p.2∣N*(period (3*k)*period (3*k)) by
    obtain ⟨N,j,h,tot,sz,pay⟩ := this
    have exp := (Nat.le_div_iff_mul_le (show 0<k+1 by omega)).mpr (Nat.le_trans tot l)
    have cost := Nat.le_trans sz (Nat.pow_le_pow_right (Nat.mul_pos lp lp) exp)
    exact ⟨_,Nat.mul_pos h (Nat.mul_pos (period_pos _) (period_pos _)),Nat.mul_le_mul_right _ cost,pay⟩
  induction M with
  | nil => exact ⟨1,0,by decide,by simp,by simp,by simp⟩
  | cons p M ih =>
    have len : weight (p::M)=p.1+weight M := by simp [weight]
    obtain ⟨N,j,h,tot,sz,pay⟩ := ih (by omega) (fun _ i => ok _ (List.mem_cons_of_mem _ i))
      (fun _ i => fee _ (List.mem_cons_of_mem _ i))
    obtain ⟨g,hg⟩ := ok p List.mem_cons_self
    by_cases s : p.1≤k
    · refine ⟨N,j,h,by omega,sz,?_⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact Nat.dvd_trans (fee _ List.mem_cons_self s) (Nat.dvd_mul_left _ _)
      exact pay _ hq
    · refine ⟨N*p.2,j+1,Nat.mul_pos h g,?_,?_,?_⟩
      · rw [Nat.succ_mul]; omega
      · rw [Nat.pow_succ]
        have le : p.1≤L := by omega
        exact Nat.mul_le_mul sz (Nat.le_trans hg (Nat.mul_le_mul le le))
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_mul_right _ _)
        rw [Nat.mul_right_comm]
        exact Nat.dvd_trans (pay _ hq) (Nat.dvd_mul_right _ _)

theorem modest (side : Side x y A B)
    (w : 3*(mass A+mass B)+2*weight M≤3*n) (ok : Proper M) (hw : weight M≤L) (lp : 0<L)
    (width : Routed x y M) (steep : k+1<mark x y) (hx : 0<x) :
    JointPay A B M (cutValue n * direct L k) := by
  obtain ⟨P,p,le,ac⟩ := (cut_spec n).1 _ _ _ _ (by omega : mass A+mass B≤n) side
  obtain ⟨N,q,r,s⟩ := slopes hw lp ok (short_fee width steep hx ok)
  exact ⟨P*N,Nat.mul_pos p q,Nat.mul_le_mul le r,
    fun _ _ _ _ i j => Int.dvd_trans (ac _ _ _ _ i j) (Int.ofNat_dvd.mpr (Nat.dvd_mul_right _ _)),
    fun _ i => Nat.dvd_trans (s _ i) (Nat.dvd_mul_left _ _)⟩

theorem adaptive (hn : 0<L) (hL : weight M≤L) (hx : 0<x) (xy : x≤y) (pk : 0<K) (side : Side x y A B)
    (w : 3*(mass A+mass B)+2*weight M≤3*n) (ok : Proper M) (spare : 6*bill (mark x y) K≤weight M) :
    JointPay A B M (cutValue n * tax L K) := by
  obtain ⟨E,c,g⟩ := palette hx xy K
  obtain ⟨C,F,k,l,v,p,q,f,h⟩ := process g ok hL
  have r : Side x y (A++C) (B++E) := by
    constructor
    · intro a i;exact (List.mem_append.mp i).elim (side.1 _) (v _)
    intro a i;exact (List.mem_append.mp i).elim (side.2 _) (g.1 _)
  have sz : mass (A++C)+mass (B++E)≤n := by rw [mass_append,mass_append];omega
  obtain ⟨P,pos,le,dv⟩ := (cut_spec n).1 x y _ _ sz r
  have z : k≤L/K := (Nat.le_div_iff_mul_le pk).mpr (by omega)
  refine ⟨P*(F*period 4096),Nat.mul_pos pos (Nat.mul_pos p (period_pos _)),
    Nat.mul_le_mul le (Nat.mul_le_mul_right _ (Nat.le_trans q
      (Nat.pow_le_pow_right (Nat.mul_pos (by omega) (by omega)) z))),?_,h _ ?_⟩
  · intro a b c d i j
    exact Int.dvd_trans (dv _ _ _ _ (List.mem_append.mpr (.inl i)) (List.mem_append.mpr (.inl j)))
      (Int.ofNat_dvd.mpr (Nat.dvd_mul_right _ _))
  intro a b c d i j
  exact dv _ _ _ _ (List.mem_append.mpr (.inr i)) (List.mem_append.mpr (.inr j))


end ILR.Joint.Hinge
