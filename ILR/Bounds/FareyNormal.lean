import ILR.Bounds.FareyPeel
/-! Normalize both rows. A pure-color edge is paid using red and blue
axis costs. Removed very fast right clocks have only high-cost pairs
against left periods containing any blue step. -/
namespace ILR.Joint.Previsit.Reset
open Free Spectrum
open Bridge (Slot red blue shade_len mstep lcmList list_spec list_pos slots slots_len
  front front_zero front_bound aligned_prefix residual color_step front_step)
open Direct (addR addL scaleR scaleL)
variable {a b c d i j k l n m x y r s t p q z h Y : Nat} {A B : Row} {L : List Nat}

variable {S P : List Nat} {u v : Nat × Nat} {K : Nat}

open Bridge (Fee Tiny absolute present square cube cubeRoot cube_spec
  heavy_light big_cost reduce_row absolute_bound overhead_power row_payment count_large largeRow)
open Direct (heavyFee toll wages costH bits mulbits)
variable {C E : Row} {F D : Nat}

open Tail.Thin (raise)
open Kink.Thin (x_pos y_pos axis)

variable {j₀ : Nat}


theorem uniquePrimitive (hu : divisor u=1) (hv : divisor v=1) (eq : wedge u v=0) :
    u=v := by
  obtain ⟨a,b⟩ := u
  obtain ⟨c,d⟩ := v
  change a.gcd b=1 at hu
  change c.gcd d=1 at hv
  change det a b c d=0 at eq
  rw [det,←Int.ofNat_mul,←Int.ofNat_mul] at eq
  have e : a*d=b*c := by omega
  have f : Nat.gcd (a*c) (b*c)=Nat.gcd (a*c) (a*d) := by rw [e]
  have l : Nat.gcd (a*d) (b*d)=Nat.gcd (b*c) (b*d) := by rw [e]
  rw [Nat.gcd_mul_right,Nat.gcd_mul_left,hu,hv,Nat.one_mul,Nat.mul_one] at f l
  rw [f,l]

theorem directions (prim : ∀u∈A,divisor u=1) :
    ∃C : Row,C⊆A ∧ A⊆C ∧ mass C≤mass A ∧ Clean C := by
  obtain ⟨C,s,m,c,g⟩ := prune A
  refine ⟨C,s,?_,m,c⟩
  intro u h
  obtain ⟨v,t,e⟩ := g u h
  rwa [uniquePrimitive (prim _ h) (prim _ (s t)) e]

theorem axisCharge (g : Budget n Y) (A : Row) (m : mass A≤n) (f : Nat×Nat→Nat)
    (h : ∀u∈A,0<f u ∧ f u≤u.1+u.2) :
    ∃P,0<P ∧ P≤(n+1)^(4*Y) ∧ ∀u∈A,f u∣P := by
  obtain ⟨P,p,b,w⟩ := axis f m h g.pos (cube_spec _).2
  exact ⟨P,p,Nat.le_trans b g.heavy,w⟩

theorem primitiveFit (top : Cap n K) (g : Budget n Y) (pos : 0<K)
    (side : Side x y A B) (lean : y≤x)
    (pa : ∀u∈A,divisor u=1) (pb : ∀v∈B,divisor v=1)
    (sz : mass A+mass B+1000*Y≤n) :
    Fee absolute A B (K*(n+1)^(80544*Y)) := by
  obtain ⟨C,f,f',m,ca⟩ := directions pa
  obtain ⟨E,l,l',r,cb⟩ := directions pb
  have left (u) (i : u∈hot C) : 0<u.2 ∧ u.2<u.1 := by
    obtain ⟨d,z⟩ := List.mem_filter.mp i
    exact ⟨of_decide_eq_true z,low_side (mirror_side side) lean
      (List.mem_map.mpr ⟨u,f d,rfl⟩)⟩
  have right (v) (j : v∈green Y E) :
      0<v.1 ∧ 0<v.2 ∧ Nat.gcd v.1 v.2=1 ∧ v.1+v.2≤2*Y*v.2 := by
    obtain ⟨d,z⟩ := List.mem_filter.mp j
    have e := of_decide_eq_true z
    exact ⟨e.1,y_pos (side.2 _ (l d)),pb _ (l d),e.2⟩
  have z : Side x y (hot C) (green Y E) :=
    ⟨fun _ i => side.1 _ (f (List.mem_filter.mp i).1),
     fun _ j => side.2 _ (l (List.mem_filter.mp j).1)⟩
  have size : mass (hot C)+mass (green Y E)+1000*Y≤n := by
    have a : mass (hot C)≤mass C := massFilter _ _
    have b : mass (green Y E)≤mass E := massFilter _ _
    omega
  obtain ⟨P,t,p,main⟩ := camera top g pos z (filteredClean ca _) (filteredClean cb _)
    left right size
  obtain ⟨D,t',d,tax⟩ := shadeTax g side (by omega)
  obtain ⟨M,tM,bM,rM⟩ := axisCharge g A (by omega) Prod.fst
    (fun _ i => ⟨x_pos (side.1 _ i),Nat.le_add_right _ _⟩)
  obtain ⟨N,tN,bN,rN⟩ := axisCharge g B (by omega) Prod.snd
    (fun _ j => ⟨y_pos (side.2 _ j),Nat.le_add_left _ _⟩)
  refine ⟨P*D*(M*N),Nat.mul_pos (Nat.mul_pos t t') (Nat.mul_pos tM tN),?_,?_⟩
  · apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul p d) (Nat.mul_le_mul bM bN))
    rw [Nat.mul_assoc K,Nat.mul_assoc K,←Nat.pow_add,←Nat.pow_add,←Nat.pow_add,
      show 40536*Y+40000*Y+(4*Y+4*Y)=80544*Y by omega]
    exact Nat.le_refl _
  rintro ⟨a,b⟩ i ⟨c,d⟩ j
  by_cases e : b=0 ∨ c=0
  · have q : (b:Int)*c=0 := by rcases e with rfl|rfl <;> simp
    change (det a b c d).natAbs∣_
    rw [det,q,Int.sub_zero,Int.natAbs_mul,Int.natAbs_ofNat,Int.natAbs_ofNat]
    exact Nat.dvd_trans (Nat.mul_dvd_mul (rM _ i) (rN _ j)) (Nat.dvd_mul_left _ _)
  apply Nat.dvd_trans _ (Nat.dvd_mul_right (P*D) (M*N))
  by_cases tooFast : 2*Y*d<c+d
  · exact Nat.dvd_trans (tax _ i _ j (highBlocked side i j (by omega) tooFast))
      (Nat.dvd_mul_left _ _)
  exact Nat.dvd_trans (main _ (List.mem_filter.mpr ⟨f' i,decide_eq_true (by dsimp;omega)⟩)
      _ (List.mem_filter.mpr ⟨l' j,decide_eq_true (by dsimp;omega)⟩)) (Nat.dvd_mul_right _ _)

theorem fitNormal (top : Cap n K) (g : Budget n Y) (pos : 0<K)
    (side : Side x y A B) (lean : y≤x) (sz : mass A+mass B+1000*Y≤n) :
    Fee absolute A B (K*(n+1)^(80552*Y)) := by
  have norm (C : Row) (h : ∀u∈C,0<u.1+u.2) : ∀u∈C.map normalize,divisor u=1 := by
    intro u t
    obtain ⟨v,e,rfl⟩ := List.mem_map.mp t
    exact primitive (h _ e)
  have a (u) (i : u∈A) := (strict_length (side.1 u i)).1
  have b (u) (i : u∈B) := (strict_length (side.2 u i)).2
  have v := normalize_mass A
  have w := normalize_mass B
  obtain ⟨P,p,price,rem⟩ := primitiveFit top g pos (normalize_side side) lean
    (norm _ a) (norm _ b) (by omega)
  obtain ⟨M,tM,bM,rM⟩ := axisCharge g A (by omega) divisor (fun _ i => bounds (a _ i))
  obtain ⟨N,tN,bN,rN⟩ := axisCharge g B (by omega) divisor (fun _ i => bounds (b _ i))
  refine ⟨P*(M*N),Nat.mul_pos p (Nat.mul_pos tM tN),?_,?_⟩
  · apply Nat.le_trans (Nat.mul_le_mul price (Nat.mul_le_mul bM bN))
    rw [Nat.mul_assoc K,←Nat.pow_add,←Nat.pow_add,show 80544*Y+(4*Y+4*Y)=80552*Y by omega]
    exact Nat.le_refl _
  intro u i v j
  change (wedge u v).natAbs∣_
  rw [wedge_left,wedge_right (normalize u) v,Int.natAbs_mul,Int.natAbs_mul,
    Int.natAbs_ofNat,Int.natAbs_ofNat,←Nat.mul_assoc,Nat.mul_comm (divisor u*divisor v)]
  exact Nat.mul_dvd_mul (rem _ (List.mem_map_of_mem i) _ (List.mem_map_of_mem j))
    (Nat.mul_dvd_mul (rM _ i) (rN _ j))

theorem trimFit (top : Cap n K) (g : Budget n Y) (pos : 0<K)
    (side : Side x y A B) (sz : mass A+mass B+1000*Y≤n) :
    Fee absolute A B (K*(n+1)^(80552*Y)) := by
  rcases Nat.le_total y x with t|t
  · exact fitNormal top g pos side t sz
  exact mirror_back (fitNormal top g pos (mirror_side side) t
    (by rw [mirror_mass,mirror_mass];omega))

end ILR.Joint.Previsit.Reset
