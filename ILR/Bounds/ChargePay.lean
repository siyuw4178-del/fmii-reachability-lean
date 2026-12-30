import ILR.Bounds.ChargeCredit
/-! Payment for all pairs, both sorts of strip, and omitted blue lengths. -/
namespace ILR.Joint.Charge
open Free Reinvest Fusion
variable {a b c d i j k l m n p q r s t x y z h K Q D R L P : Nat}
  {U V U' V' X Y Z : List Nat} {A B C E M A' B' M' : Row} {G : Graph n} {u v w : Fin n} {S S' T : List (Fin n)}
open Bridge (square cube cut_floor cut_pos absolute absolute_bound largeRow big_cost row_charge)
open Kink.Thin (x_pos y_pos axis)
open Direct (bits mulbits powUp changePow doublePow)



noncomputable def floorCost (n : Nat) := 60*(n*(cutValue n * extra n))
noncomputable def ceiling (n : Nat) := n*floorCost n

theorem extra_pos (hn : 0<n) : 0<extra n :=
  Nat.mul_pos (Nat.pow_pos (Nat.mul_pos (by omega) (by omega))) (period_pos _)

theorem floor_pos (hn : 0<n) : 0<floorCost n :=
  Nat.mul_pos (by decide) (Nat.mul_pos hn (Nat.mul_pos (cut_pos _) (extra_pos hn)))

def Stamp (G : Graph n) (D x y : Nat) (A B M : Row) :=
  ∃P, 0<P ∧ P≤floorCost n ∧ Debt G A B M D x y P ∧ Across A B P ∧
     (∀a,(a,0)∈A → a∣P) ∧ ∀d,(0,d)∈B → d∣P

theorem empty (hn : 0<n) (side : Side x y A B) (c : 3*(mass A+mass B)+2*weight M≤3*n)
    (sm : Proper M) (e : A=[] ∨ B=[]) : Stamp G D x y A B M := by
  obtain ⟨X,lx,hx,kx⟩ := carry (A++B) (by
    intro v i
    rcases List.mem_append.mp i with i|i
    · exact (strict_length (side.1 _ i)).1
    exact (strict_length (side.2 _ i)).2)
  rw [mass_append] at lx
  have pr : Proper (M++X) := fun _ m => (List.mem_append.mp m).elim (sm _) (hx _)
  have hv : Heavy 1 1 (M++X) := by
    intro z i
    obtain ⟨h,q⟩ := pr _ i
    by_cases zz : z.1=0
    · rw [zz,Nat.zero_mul] at q;omega
    omega
  obtain ⟨P,p,v,_,dv⟩ := together hn (by decide : 0<1) (Nat.le_refl _)
    (by simp [Side] : Side 1 1 [] []) (by rw [weight_add];simp only [mass,List.map_nil,List.sum_nil];omega) pr hv
  have le : P≤n*(cutValue n*extra n) := Nat.le_trans v (Nat.le_mul_of_pos_left _ hn)
  have send : ∀i j,(i,j)∈A ∨ (i,j)∈B → i+j∣60*P := by
    intro i j mem
    have w := dv _ (List.mem_append.mpr (.inr (kx (i,j) (List.mem_append.mpr mem))))
    exact Nat.dvd_trans w (Nat.dvd_mul_left _ _)
  refine ⟨60*P,Nat.mul_pos (by decide) p,Nat.mul_le_mul_left _ le,
    ⟨Nat.dvd_mul_right _ _,?_,fun i j m _ _ => send _ _ m⟩,?_,
    fun _ h => send _ _ (.inl h),fun _ h => by simpa using send _ _ (.inr h)⟩
  · intro w i;exact Nat.dvd_trans (dv w (List.mem_append.mpr (.inl i))) (Nat.dvd_mul_left _ _)
  intro i j r s m l
  exact False.elim (e.elim (fun eq => List.not_mem_nil (eq ▸ m : (i,j)∈([]:Row)))
    (fun eq => List.not_mem_nil (eq ▸ l : (r,s)∈([]:Row))))

theorem stamp (hn : 0<n) (par : ParallelAt G D x y) (side : Side x y A B)
    (c : 3*(mass A+mass B)+2*weight M≤3*n) (sm : Proper M) (heavy : Heavy x y M)
    (hx : 0<x) (xy : x≤y) : Stamp G D x y A B M := by
  by_cases e : A=[] ∨ B=[]
  · exact empty hn side c sm e
  obtain ⟨P,p,v,ac,dv⟩ := together hn hx xy side c sm heavy
  obtain ⟨h,z,r,send⟩ := common (all_scc G) par hn (fun t => e (.inl t)) (fun u => e (.inr u)) ac
  have le : P∣60*(h*P) := Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_mul_left _ _)
  refine ⟨60*(h*P),Nat.mul_pos (by decide) (Nat.mul_pos z p),Nat.mul_le_mul_left _ (Nat.mul_le_mul r v),
    ⟨Nat.dvd_mul_right _ _,fun w i => Nat.dvd_trans (dv w i) le,?_⟩,?_,?_,?_⟩
  · intro i j m f st;exact Nat.dvd_trans (send i j m f st) (Nat.dvd_mul_left _ _)
  · intro i j r s u v
    exact Int.dvd_trans (ac _ _ _ _ u v) (Int.ofNat_dvd.mpr le)
  · intro a i
    obtain ⟨k,l,j⟩ := Bridge.present (show B≠[] from fun s => e (.inr s))
    have q := ac _ _ _ _ i j
    rw [det,←Int.ofNat_mul,←Int.ofNat_mul,Nat.zero_mul,Int.ofNat_zero,Int.sub_zero] at q
    exact Nat.dvd_trans (Nat.dvd_trans (Nat.dvd_mul_right _ _) (Int.ofNat_dvd.mp q)) le
  intro d j
  obtain ⟨k,l,i⟩ := Bridge.present (show A≠[] from fun s => e (.inl s))
  have q := ac _ _ _ _ i j
  rw [det,←Int.ofNat_mul,←Int.ofNat_mul,Nat.mul_zero,Int.ofNat_zero,Int.sub_zero] at q
  exact Nat.dvd_trans (Nat.dvd_trans (Nat.dvd_mul_left _ _) (Int.ofNat_dvd.mp q)) le

theorem pay (hn : 0<n) (par : ParallelAt G D x y) (hx : 0<x) (xy : x≤y)
    (pk : Plan G (List.finRange n) n D x y A B M X Y) :
    ∃P, P≤ceiling n ∧ EdgePaid G n D P x y := by
  have c := pk.cost
  have yhi := pk.blue
  rw [List.length_finRange] at c yhi
  obtain ⟨h,V,hp,bn,rs,pv,cover⟩ := credit hn yhi
  have side := extend_side pk.cut hx (by omega) pk.red pv
  obtain ⟨P,p,v,k,ac,lh,rh⟩ := stamp hn par side
    (by rw [mass_append,mass_append,red_length,blue_length];omega) pk.small pk.heavy hx xy
  have step : P∣h*P := Nat.dvd_mul_left _ _
  have sub : Debt G A B M D x y P := k.sub
    (fun _ i => List.mem_append.mpr (.inl i)) (fun _ i => List.mem_append.mpr (.inl i)) (fun _ i => i)
  have blue (d : Nat) (hd : d∈V) : (0,d)∈B++blueAxis V :=
    List.mem_append.mpr (.inr (List.mem_map.mpr ⟨d,hd,rfl⟩))
  refine ⟨h*P,Nat.mul_le_mul bn v,pk.pays (all_scc G) (Nat.mul_pos hp p)
    ⟨⟨Nat.dvd_trans sub.1 step,fun _ e => Nat.dvd_trans (sub.2.1 _ e) step,
      fun _ _ i j l => Nat.dvd_trans (sub.2.2 _ _ i j l) step⟩,?_,?_,?_⟩ ?_⟩
  · intro d j
    exact Nat.dvd_trans (rh _ (List.mem_append.mpr (.inl j))) step
  · intro d i
    rcases cover _ i with rfl|j
    · exact Nat.dvd_mul_right _ _
    exact Nat.dvd_trans (rh _ (blue _ j)) step
  · intro a i d j
    have red : (a,0)∈A++redAxis X := List.mem_append.mpr (.inr (List.mem_map.mpr ⟨a,i,rfl⟩))
    rcases cover _ j with rfl|l
    · rw [Nat.mul_comm a]
      exact Nat.mul_dvd_mul_left _ (lh _ red)
    have f := ac _ _ _ _ red (blue _ l)
    rw [det,←Int.ofNat_mul,←Int.ofNat_mul,Nat.mul_zero,Int.ofNat_zero,Int.sub_zero] at f
    exact Nat.dvd_trans (Int.ofNat_dvd.mp f) step
  intro i j k l u v
  exact Int.dvd_trans (ac _ _ _ _ (List.mem_append.mpr (.inl u)) (List.mem_append.mpr (.inl v)))
    (Int.ofNat_dvd.mpr step)

end ILR.Joint.Charge
