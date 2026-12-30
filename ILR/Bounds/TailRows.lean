import ILR.Bounds.TailGraph
namespace ILR.Joint.Tail.Thin
open Free
open Bridge (lcmList list_spec list_pos Fee Tiny absolute present square cube cubeRoot cube_spec
  heavy_light big_cost reduce_row absolute_bound overhead_power row_payment count_large largeRow)
open Direct (heavyFee toll wages costH bits mulbits)
open Direct.Thin (dirt gateCount free_up borders line exposure)
open Kink.Thin (normal_length unit normal x_pos y_pos axis)
variable {a b c d i j k l n m x y r s t p q z u v h K P Y F D : Nat} {A B C E : Row}


def swap (A : Row) := A.map Prod.swap

theorem swapped (a b c d : Nat) : det d c b a=det a b c d := by
  rw [det,det,Int.mul_comm (d:Int),Int.mul_comm (c:Int)]

theorem swap_mass (A : Row) : mass (swap A)=mass A := by
  induction A with
  | nil => rfl
  | cons v A ih =>
    simp only [swap,mass,List.map_cons,List.sum_cons,Prod.swap] at ih ⊢
    omega

theorem swap_mem (h : (a,b)∈A) : (b,a)∈swap A := List.mem_map.mpr ⟨_,h,rfl⟩

theorem side_swap (h : Side x y A B) : Side y x (swap B) (swap A) := by
  constructor
  · intro v hv
    obtain ⟨⟨c,d⟩,hc,rfl⟩ := List.mem_map.mp hv
    change 0<det d c y x;rw [swapped];exact h.2 _ hc
  intro v hv
  obtain ⟨⟨a,b⟩,ha,rfl⟩ := List.mem_map.mp hv
  change 0<det y x b a;rw [swapped];exact h.1 _ ha

def Leaning (A : Row) := ∀ a b, (a,b)∈A → b≤a

theorem slope (side : Side x y A B) (g : y≤x) : Leaning A := by
  intro a b h
  have p : 0<det a b x y := side.1 _ h
  rw [det,←Int.ofNat_mul,←Int.ofNat_mul] at p
  have := Nat.mul_le_mul_left a g
  exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_right (by omega : b*x<a*x))

theorem rev_fee (h : Fee absolute (swap B) (swap A) K) : Fee absolute A B K := by
  obtain ⟨M,p,le,e⟩ := h
  refine ⟨M,p,le,?_⟩
  rintro ⟨a,b⟩ ha ⟨c,d⟩ hb
  have u := e _ (swap_mem hb) _ (swap_mem ha)
  change (det d c b a).natAbs∣M at u
  rwa [swapped] at u

theorem toll_bound (F : Rig) (sz : F.W+F.M≤n) (hn : 0<n) (hj : n<cube (j+1)) :
    F.toll≤heavyFee n 0 j := by
  unfold Rig.W Rig.M at sz
  obtain ⟨M,p,v,d⟩ := wages (n:=n) (side_swap F.side)
    (by rw [swap_mass];omega) (by omega) hn hj
  apply Nat.le_trans _ v
  apply Nat.le_of_dvd p
  apply (list_spec _ _).mpr
  intro u h
  obtain ⟨⟨a,b⟩,ha,rfl⟩ := List.mem_map.mp h
  have f : 0<det F.x F.y a b := F.side.2 _ ha
  change (det F.x F.y a b).toNat ∣ M
  rw [show (det F.x F.y a b).toNat=(det F.x F.y a b).natAbs by omega,←swapped]
  exact d _ _ (swap_mem ha)

def clean (p : Nat × Nat) := (unit p.swap).swap

theorem cleaner (h : 0<d) :
    (clean (c,d)).1.gcd (clean (c,d)).2=1 ∧
    ∀ a b, det a b c d=
      det a b (clean (c,d)).1 (clean (c,d)).2*(↑(d.gcd c):Int) := by
  have z := normal (b:=c) h
  refine ⟨?_,?_⟩
  · rw [Nat.gcd_comm];exact z.1
  intro a b
  rw [←swapped,←swapped a b (clean _).1 (clean _).2]
  exact z.2.2 b a

theorem clean_mass (A : Row) : mass (A.map clean)≤mass A := by
  induction A with
  | nil => simp [mass]
  | cons x A ih =>
    obtain ⟨a,b⟩ := x
    simp only [mass,List.map_cons,List.sum_cons] at ih ⊢
    exact Nat.add_le_add (Nat.add_le_add (Nat.div_le_self _ _) (Nat.div_le_self _ _)) ih

theorem clean_side (w : Side x y A B) : Side x y A (B.map clean) := by
  refine ⟨w.1,?_⟩
  intro v h
  obtain ⟨⟨c,d⟩,hb,rfl⟩ := List.mem_map.mp h
  have z : 0<det x y c d := w.2 _ hb
  have e := (cleaner (c:=c) (y_pos z)).2 x y
  rw [e] at z
  exact Int.lt_of_mul_lt_mul_right (by rwa [Int.zero_mul]) (Int.ofNat_nonneg (d.gcd c))

end ILR.Joint.Tail.Thin
