import ILR.Bounds.FusionCost
/-! All paid marks on the strip are parallel.  One reference length
multiplies an across payment and pays every marked strip length. -/
namespace ILR.Joint.Fusion
open Free Reinvest
variable {a b c d i j k l m n p q r s t x y z h K Q D R L P : Nat}
  {A B C E M A' B' M' : Row} {G : Graph n} {u v w : Fin n} {S S' T : List (Fin n)}
open Bridge (square cube cut_floor cut_pos absolute absolute_bound largeRow big_cost row_charge)
open Kink.Thin (x_pos y_pos axis)
open Direct (bits mulbits powUp changePow doublePow)


theorem marked (col : det i j c d=0) (h : det i j x y∣ (P:Int)) : i+j∣(c+d)*P := by
  have z := orientation i j c d x y
  rw [col,Int.mul_zero,Int.zero_add] at z
  obtain ⟨k,t⟩ := h
  apply Int.ofNat_dvd.mp
  rw [Int.ofNat_mul,Int.ofNat_add,Int.ofNat_add,t,←Int.mul_assoc,z,Int.mul_assoc]
  exact Int.dvd_mul_right _ _

theorem common (sc : SCCBound G t) (par : ParallelAt G D x y) (ht : 0<t)
    (na : A≠[]) (nb : B≠[]) (ac : Across A B P) :
    ∃h,0<h ∧ h≤t ∧
      ∀i j,(i,j)∈A ∨ (i,j)∈B → (∃v,Circuit G v i j) → Strip D i j x y → i+j∣h*P := by
  by_cases e : ∃w c d,Circuit G w c d ∧ Strip D c d x y
  · obtain ⟨w,c,d,f,l⟩ := e
    obtain ⟨a1,a2,la⟩ := Bridge.present na
    obtain ⟨b1,b2,lb⟩ := Bridge.present nb
    refine ⟨c+d,(f.size sc).1,(f.size sc).2,?_⟩
    intro i j m g z
    obtain ⟨v,g⟩ := g
    have cl := par v w _ _ _ _ g f z l
    rcases m with m|m
    · exact marked cl (ac _ _ _ _ m lb)
    exact marked (x:=a1) (y:=a2) cl
      (by rw [flip_det];exact Int.neg_dvd.mpr (ac _ _ _ _ la m))
  exact ⟨1,by decide,ht,fun i j _ k st =>
    k.elim fun u h => (e ⟨u,i,j,h,st⟩).elim⟩

theorem carry (A : Row) (pos : ∀p∈A,0<p.1+p.2) :
    ∃M,weight M=mass A ∧ Proper M ∧ ∀s∈A,(s.1+s.2,s.1+s.2)∈M := by
  induction A with
  | nil => exact ⟨[],by simp [weight,mass],by simp [Proper],by simp⟩
  | cons u l ih =>
    obtain ⟨M,m,a,b⟩ := ih (fun _ i => pos _ (List.mem_cons_of_mem _ i))
    refine ⟨(u.1+u.2,u.1+u.2)::M,?_,?_,?_⟩
    · simp only [weight,mass,List.map_cons,List.sum_cons,m] at *;omega
    · intro p h
      rcases List.mem_cons.mp h with rfl|h
      · have v := pos u List.mem_cons_self
        exact ⟨v,Nat.le_mul_of_pos_right _ v⟩
      exact a _ h
    intro p h
    rcases List.mem_cons.mp h with rfl|h
    · exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (b p h)

noncomputable def capFee (n a b : Nat) := 60*(n*price n a b)

namespace Band
variable (g : Band n a b)
include g

theorem pay (par : ParallelAt G D x y) (pk : Ledger G (List.finRange n) n D x y A B M) :
    ∃P, P≤capFee n a b ∧ EdgePaid G n D P x y := by
  have c := pk.budget
  rw [List.length_finRange] at c
  have pos := g.pos
  have sc := all_scc G
  by_cases e : A=[] ∨ B=[]
  · obtain ⟨X,lx,hx,kx⟩ := carry (A++B) (by
      intro v i
      rcases List.mem_append.mp i with i|i
      · exact (strict_length (pk.cut.1 _ i)).1
      exact (strict_length (pk.cut.2 _ i)).2)
    rw [mass_append] at lx
    obtain ⟨P,p,v,dv⟩ := g.bare (show weight (M++X)≤2*n by rw [weight_add];omega)
      (fun _ m => (List.mem_append.mp m).elim (pk.small _) (hx _))
    have le : P≤n*price n a b := Nat.le_trans v (Nat.le_trans
      (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)) (Nat.le_mul_of_pos_left _ pos))
    refine ⟨60*P,Nat.mul_le_mul_left _ le,pk.pays sc (Nat.mul_pos (by decide) p)
      ⟨Nat.dvd_mul_right _ _,?_,?_⟩ ?_⟩
    · intro w i;exact Nat.dvd_trans (dv w (List.mem_append.mpr (.inl i))) (Nat.dvd_mul_left _ _)
    · intro i j mem _ _
      have w := dv _ (List.mem_append.mpr (.inr (kx (i,j) (List.mem_append.mpr mem))))
      exact Nat.dvd_trans w (Nat.dvd_mul_left _ _)
    intro i j r s m l
    exact False.elim (e.elim (fun eq => List.not_mem_nil (eq ▸ m : (i,j)∈([]:Row)))
      (fun eq => List.not_mem_nil (eq ▸ l : (r,s)∈([]:Row))))
  obtain ⟨P,p,v,ac,dv⟩ := g.together pk.cut c pk.small
  obtain ⟨h,z,r,send⟩ := common sc par pos (fun t => e (.inl t)) (fun u => e (.inr u)) ac
  have le : P∣60*(h*P) := Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_mul_left _ _)
  refine ⟨60*(h*P),Nat.mul_le_mul_left _ (Nat.mul_le_mul r v),
    pk.pays sc (Nat.mul_pos (by decide) (Nat.mul_pos z p))
      ⟨Nat.dvd_mul_right _ _,fun w i => Nat.dvd_trans (dv w i) le,?_⟩ ?_⟩
  · intro i j m f st;exact Nat.dvd_trans (send i j m f st) (Nat.dvd_mul_left _ _)
  intro i j r s u v
  exact Int.dvd_trans (ac _ _ _ _ u v) (Int.ofNat_dvd.mpr le)

end Band
end ILR.Joint.Fusion
