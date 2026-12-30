import ILR.Bounds.ReinvestPalette
/-! Pay every crossing and every mixed determinant by a single enlarged
    cut of the ORIGINAL size, plus a price for a bounded tail. -/
namespace ILR.Joint.Reinvest
open Free
variable {a b c d i j k l m n p q r s t u v x y z h K Q D R L P : Nat} {A B C E M : Row}


def Proper (M : Row) := ∀e∈M,0<e.2 ∧ e.2≤e.1*e.1

theorem process (g : Palette B x y K) (ps : Proper M) (sz : weight M≤n) :
    ∃ A F k, 2*mass A≤weight M ∧ (∀w∈A,0<det w.1 w.2 x y) ∧
       0<F ∧ F≤(n*n)^k ∧ k*K≤weight M ∧
       ∀ P, Across A B P → ∀w∈M, w.2 ∣ P*(F*period 4096) := by
  induction M with
  | nil => exact ⟨[],1,0,by simp [mass],by simp,by decide,by simp,by simp,by simp⟩
  | cons e M ih =>
    have add : weight (e::M)=e.1+weight M := by simp [weight]
    obtain ⟨A,F,k,l,sa,t,z,w,u⟩ := ih (fun _ i => ps _ (List.mem_cons_of_mem _ i)) (by omega)
    obtain ⟨pos,h⟩ := ps e List.mem_cons_self
    by_cases a : e.2<4096
    · refine ⟨A,F,k,by omega,sa,t,z,by omega,?_⟩
      intro P pay d i
      rcases List.mem_cons.mp i with rfl | i
      · exact Nat.dvd_trans (period_dvd pos (by omega))
          (Nat.dvd_trans (Nat.dvd_mul_left _ F) (Nat.dvd_mul_left _ P))
      exact u _ pay _ i
    by_cases b : e.2≤K*K
    · obtain ⟨c,d,q,v,left,_,m,f⟩ := g.2 e.2 e.1 (by omega) b h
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
    have many : K≤e.1 := Nat.le_of_not_lt (fun ne => b
      (Nat.le_trans h (Nat.mul_le_mul (Nat.le_of_lt ne) (Nat.le_of_lt ne))))
    have se : e.1≤n := by omega
    refine ⟨A,F*e.2,k+1,by omega,sa,Nat.mul_pos t pos,?_,?_,?_⟩
    · rw [Nat.pow_succ];exact Nat.mul_le_mul z (Nat.le_trans h (Nat.mul_le_mul se se))
    · rw [Nat.succ_mul];omega
    intro P pay p j
    rw [Nat.mul_right_comm F,←Nat.mul_assoc P]
    rcases List.mem_cons.mp j with rfl|j
    · exact Nat.dvd_mul_left _ _
    exact Nat.dvd_trans (u _ pay _ j) (Nat.dvd_mul_right _ _)

def JointPay (A B M : Row) (R : Nat) :=
    ∃P, 0<P ∧ P≤R ∧ Across A B P ∧ ∀w∈M, w.2∣P

theorem JointPay.raise (g : JointPay A B M P) (h : P≤R) : JointPay A B M R := by
  obtain ⟨L,p,t,f,u⟩ := g
  exact ⟨L,p,Nat.le_trans t h,f,u⟩

def tax (n K : Nat) := (n*n)^(n/K)*period 4096

theorem merge (hn : 0<n) (hx : 0<x) (xy : x≤y) (pk : 0<K) (side : Side x y A B)
    (w : mass A+mass B+weight M≤n) (ok : Proper M) (spare : 2*bill (mark x y) K≤weight M) :
    JointPay A B M (cutValue n * tax n K) := by
  obtain ⟨E,c,g⟩ := palette hx xy K
  obtain ⟨C,F,k,l,v,p,q,f,h⟩ := process g ok (by omega : weight M≤n)
  have r : Side x y (A++C) (B++E) := by
    constructor
    · intro a i;exact (List.mem_append.mp i).elim (side.1 _) (v _)
    intro a i;exact (List.mem_append.mp i).elim (side.2 _) (g.1 _)
  have sz : mass (A++C)+mass (B++E)≤n := by rw [mass_append,mass_append];omega
  obtain ⟨P,pos,le,dv⟩ := (cut_spec n).1 x y _ _ sz r
  have z : k≤n/K := (Nat.le_div_iff_mul_le pk).mpr (by omega)
  refine ⟨P*(F*period 4096),Nat.mul_pos pos (Nat.mul_pos p (period_pos _)),
    Nat.mul_le_mul le (Nat.mul_le_mul_right _ (Nat.le_trans q
      (Nat.pow_le_pow_right (Nat.mul_pos hn hn) z))),?_,h _ ?_⟩
  · intro a b c d i j
    exact Int.dvd_trans (dv _ _ _ _ (List.mem_append.mpr (.inl i)) (List.mem_append.mpr (.inl j)))
      (Int.ofNat_dvd.mpr (Nat.dvd_mul_right _ _))
  intro a b c d i j
  exact dv _ _ _ _ (List.mem_append.mpr (.inr i)) (List.mem_append.mpr (.inr j))

theorem simple (side : Side x y A B)
    (w : mass A+mass B+weight M≤n) (ok : Proper M) (hw : weight M≤L) (lp : 0<L) (k : Nat) :
    JointPay A B M (cutValue n * mixCost L k) := by
  obtain ⟨P,p,le,ac⟩ := (cut_spec n).1 _ _ _ _ (by omega : mass A+mass B≤n) side
  obtain ⟨N,q,r,s⟩ := charge_mix lp k hw ok
  exact ⟨P*N,Nat.mul_pos p q,Nat.mul_le_mul le r,
    fun _ _ _ _ i j => Int.dvd_trans (ac _ _ _ _ i j) (Int.ofNat_dvd.mpr (Nat.dvd_mul_right _ _)),
    fun _ i => Nat.dvd_trans (s _ i) (Nat.dvd_mul_left _ _)⟩

end ILR.Joint.Reinvest
