import ILR.Bounds.ChargePalette
/-! Pay all but fewer than 786432 additional determinants inside
the original cut. Small values have a fixed common period. -/
namespace ILR.Joint.Charge
open Free Reinvest Fusion
variable {a b c d i j k l m n p q r s t x y z h K Q D R L P : Nat}
  {U V U' V' X Y Z : List Nat} {A B C E M A' B' M' : Row} {G : Graph n} {u v w : Fin n} {S S' T : List (Fin n)}
open Bridge (square cube cut_floor cut_pos absolute absolute_bound largeRow big_cost row_charge)
open Kink.Thin (x_pos y_pos axis)
open Direct (bits mulbits powUp changePow doublePow)


theorem process (g : Bank B x y K) (heavy : Heavy x y M) (ps : Proper M) (sz : weight M≤n) :
    ∃ A F k, 2*mass A≤weight M ∧ (∀w∈A,0<det w.1 w.2 x y) ∧
       0<F ∧ F≤(n*n)^k ∧ k*(K+1)≤weight M ∧
       ∀ P, Across A B P → ∀w∈M, w.2 ∣ P*(F*period 16384) := by
  induction M with
  | nil => exact ⟨[],1,0,by simp [mass],by simp,by decide,by simp,by simp,by simp⟩
  | cons e M ih =>
    have add : weight (e::M)=e.1+weight M := by simp [weight]
    obtain ⟨A,F,k,l,sa,t,z,w,u⟩ := ih (fun _ i => heavy _ (List.mem_cons_of_mem _ i)) (fun _ i => ps _ (List.mem_cons_of_mem _ i)) (by omega)
    obtain ⟨pos,h⟩ := ps e List.mem_cons_self
    by_cases a : e.1<128
    · have h₀ : e.2≤16384 := Nat.le_trans h (Nat.mul_le_mul (by omega : e.1≤128) (by omega : e.1≤128))
      refine ⟨A,F,k,by omega,sa,t,z,by omega,?_⟩
      intro P pay d i
      rcases List.mem_cons.mp i with rfl | i
      · exact Nat.dvd_trans (period_dvd pos h₀)
          (Nat.dvd_trans (Nat.dvd_mul_left _ F) (Nat.dvd_mul_left _ P))
      exact u _ pay _ i
    by_cases b : e.1≤K
    · obtain ⟨c,d,q,v,left,_,m,f⟩ := g.2 e.2 e.1 (by omega) b pos h (heavy _ List.mem_cons_self)
      refine ⟨(c,d)::A,F,k,?_,?_,t,z,by omega,?_⟩
      · rw [show mass ((c,d)::A)=c+d+mass A by simp [mass]];omega
      · intro y j
        rcases List.mem_cons.mp j with rfl | j
        · exact left
        exact sa _ j
      intro P pay p j
      rcases List.mem_cons.mp j with rfl|j
      · have div := Int.ofNat_dvd.mp (Int.dvd_trans f (pay c d 1 q List.mem_cons_self v))
        exact Nat.dvd_trans div (Nat.dvd_mul_right _ _)
      exact u _ (fun _ _ _ _ i => pay _ _ _ _ (List.mem_cons_of_mem _ i)) _ j
    have se : e.1≤n := by omega
    refine ⟨A,F*e.2,k+1,by omega,sa,Nat.mul_pos t pos,?_,?_,?_⟩
    · rw [Nat.pow_succ];exact Nat.mul_le_mul z (Nat.le_trans h (Nat.mul_le_mul se se))
    · rw [Nat.succ_mul];omega
    intro P pay p j
    rw [Nat.mul_right_comm F,←Nat.mul_assoc P]
    rcases List.mem_cons.mp j with rfl|j
    · exact Nat.dvd_mul_left _ _
    exact Nat.dvd_trans (u _ pay _ j) (Nat.dvd_mul_right _ _)


def quota : Nat := 786432
def extra (n : Nat) := ((2*n)*(2*n))^quota * period 16384

theorem together (hn : 0<n) (hx : 0<x) (xy : x≤y) (side : Side x y A B)
    (w : 3*(mass A+mass B)+2*weight M≤3*n) (ok : Proper M) (rte : Heavy x y M) :
    JointPay A B M (cutValue n * extra n) := by
  let K := weight M/786432
  obtain ⟨E,c,g⟩ := bank hx xy K
  obtain ⟨C,F,k,l,v,p,q,f,h⟩ := process g rte ok (by omega : weight M≤2*n)
  have r : Side x y (A++C) (B++E) := by
    constructor
    · intro a i;exact (List.mem_append.mp i).elim (side.1 _) (v _)
    intro a i;exact (List.mem_append.mp i).elim (side.2 _) (g.1 _)
  have sz : mass (A++C)+mass (B++E)≤n := by
    rw [mass_append,mass_append];unfold K at c;omega
  obtain ⟨P,pos,le,dv⟩ := (cut_spec n).1 x y _ _ sz r
  have z : k≤quota := by
    unfold quota
    apply Classical.byContradiction;intro h
    have u := Nat.mul_le_mul_right (K+1) (show 786432≤k by omega)
    have gt : weight M<786432*(K+1) := by unfold K;omega
    omega
  unfold extra
  refine ⟨P*(F*period 16384),Nat.mul_pos pos (Nat.mul_pos p (period_pos _)),
    Nat.mul_le_mul le (Nat.mul_le_mul_right (period 16384) (Nat.le_trans q
      (Nat.pow_le_pow_right (Nat.mul_pos (by omega) (by omega)) z))),?_,h _ ?_⟩
  · intro a b c d i j
    exact Int.dvd_trans (dv _ _ _ _ (List.mem_append.mpr (.inl i)) (List.mem_append.mpr (.inl j)))
      (Int.ofNat_dvd.mpr (Nat.dvd_mul_right _ _))
  intro a b c d i j
  exact dv _ _ _ _ (List.mem_append.mpr (.inr i)) (List.mem_append.mpr (.inr j))

end ILR.Joint.Charge
