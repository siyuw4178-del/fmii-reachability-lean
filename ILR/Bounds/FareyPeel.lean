import ILR.Bounds.FareyFit
/-! Extract the clock from the fastest retained right row. Its own
states pay its entire length; the right frequency need not exceed 1/2. -/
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


theorem massFilter (A : Row) (f : Nat×Nat → Bool) : mass (A.filter f)≤mass A := by
  induction A with
  | nil => simp
  | cons u A ih =>
    rw [List.filter_cons];split <;>simp only [mass,List.map_cons,List.sum_cons] at *<;>omega

theorem eraseMass (i : u∈A) : mass (A.erase u)+u.1+u.2=mass A := by
  induction A with
  | nil => contradiction
  | cons w l ih =>
    by_cases e : w=u
    · subst w;simp [mass];omega
    have t := ih ((List.mem_cons.mp i).resolve_left (Ne.symm e))
    rw [List.erase_cons_tail (by simpa using e)]
    simp only [mass,List.map_cons,List.sum_cons] at t ⊢;omega

theorem filteredClean (g : Clean A) (f : Nat×Nat → Bool) : Clean (A.filter f) :=
  ⟨g.1.sublist List.filter_sublist,fun _ i _ j => g.2 _
    (List.mem_filter.mp i).1 _ (List.mem_filter.mp j).1⟩

def green (Y : Nat) (B : Row) :=
   B.filter fun v => decide (0<v.1 ∧ v.1+v.2≤2*Y*v.2)

def hot (A : Row) := A.filter fun u => decide (0<u.2)

theorem camera (top : Cap n K) (g : Budget n Y) (pos : 0<K)
    (side : Side x y A B) (ca : Clean A) (cb : Clean B)
    (left : ∀u∈A,0<u.2 ∧ u.2<u.1)
    (right : ∀v∈B, 0<v.1 ∧ 0<v.2 ∧ Nat.gcd v.1 v.2=1 ∧ v.1+v.2≤2*Y*v.2)
    (sz : mass A+mass B+1000*Y≤n) :
    Fee absolute A B (K*(n+1)^(40536*Y)) := by
  by_cases ep : B=[]
  · exact ⟨1,by decide,Nat.mul_pos pos (Nat.pow_pos (Nat.succ_pos _)),by rw [ep];simp⟩
  obtain ⟨c,d,h⟩ := present ep
  obtain ⟨i,j,_,_,f,_,hi⟩ := extremes (S:=fun a b => (a,b)∈B) (n:=mass B)
    (fun _ _ z => ⟨(strict_length (side.2 _ z)).2,mass_ge z⟩) h
  let C := B.erase (i,j)
  have charge : mass C+i+j=mass B := eraseMass f
  have rays : Side i j A C := by
    constructor
    · intro u e
      have l := side.1 _ e
      have t := side.2 _ f
      exact cut_increasing (strict_length l).1 (strict_length t).2 l t
    rintro ⟨a,b⟩ m
    obtain ⟨ne,e⟩ := cb.1.mem_erase_iff.mp m
    have s := (hi _ _ e).1
    have z : det i j a b≠0 := fun q => ne (cb.2 _ f _ e q).symm
    dsimp;omega
  have jp := right _ f
  have yj : i+j≤2*Y*j := jp.2.2.2
  have l := g.lo
  have reg : ReadyRows A C i j (2*Y) :=
    ⟨by omega,jp.1,jp.2.1,by omega,rays,ca,
      ⟨cb.1.erase _,fun _ e _ q => cb.2 _ (List.mem_of_mem_erase e) _ (List.mem_of_mem_erase q)⟩,
      left,fun _ e => right _ (List.mem_of_mem_erase e)⟩
  have fee := fit top g reg (by omega)
  have main := absolute_bound side (show mass A+mass B≤n by omega)
  have cost : Fee (fun v u => absolute u v) [(i,j)] A ((n+1)^(4*Y)) := by
    apply raise _ g.heavy
    apply Direct.Thin.line _ g.pos (Nat.le_refl 1) (by omega) _ (cube_spec n).2
    intro v z u w
    have e : v=(i,j) := by simpa using z
    rw [e]; exact main _ w _ f
  have sub : B⊆[(i,j)]++C := by
    intro v j'
    by_cases e : v=(i,j)
    · exact List.mem_append.mpr (.inl (by simp[e]))
    exact List.mem_append.mpr (.inr ((List.mem_erase_of_ne e).mpr j'))
  have pay := (cost.join fee.flip sub).flip
  rw [Nat.mul_comm ((n+1)^(4*Y)),Nat.mul_assoc,←Nat.pow_add,
    show 40532*Y+4*Y=40536*Y by omega] at pay
  exact pay

theorem highBlocked (side : Side x y A B) (hu : (a,b)∈A) (hv : (c,d)∈B)
    (blue : 0<b) (tooHigh : 2*Y*d<c+d) : ¬Shade (2*Y) (a,b) (c,d) := by
  have h := cut_increasing (strict_length (side.1 _ hu)).1 (strict_length (side.2 _ hv)).2
    (side.1 _ hu) (side.2 _ hv)
  have dp : 0<d := y_pos (side.2 _ hv)
  change 0<det a b c d at h
  rw [det,←Int.ofNat_mul,←Int.ofNat_mul] at h
  have g : 2*Y<a+b := by
    apply Nat.lt_of_mul_lt_mul_right (a:=d)
    have lt := Nat.mul_lt_mul_of_pos_left tooHigh blue
    have := Nat.le_mul_of_pos_left (2*Y*d) blue
    rw [Nat.add_mul]
    rw [Nat.mul_add] at lt
    omega
  have m := Nat.le_mul_of_pos_right (2*Y) dp
  have z := Nat.mul_lt_mul_of_lt_of_lt g (show 2*Y<c+d by omega)
  intro bad
  have := bad.1
  dsimp at this
  omega

end ILR.Joint.Previsit.Reset
