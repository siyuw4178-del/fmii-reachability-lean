import ILR.Bounds.PrevisitPrimes
import ILR.Bounds.PrevisitRig
namespace ILR.Joint.Previsit
open Free Spectrum
open Bridge (lcmList list_spec list_pos Fee Tiny absolute present square cube cubeRoot cube_spec
  heavy_light big_cost reduce_row absolute_bound overhead_power)
variable {a b c d i j k l n m x y r s t p q z h Y K : Nat} {A B C D : Row} {L S : List Nat}
  {u v : Nat × Nat}


namespace Fast


def boost (S : List Nat) (A : Row) := S.map (fun q => (q,1)) ++ A
def base (B : Row) : Row := (0,1)::B.filter fun v => decide (0<v.1)

theorem boosted : u∈boost S A ↔ (∃ p∈S, u=(p,1)) ∨ u∈A := by
  simp only [boost,List.mem_append,List.mem_map]
  constructor
  · rintro (⟨p,h,f⟩|e)
    · exact .inl ⟨p,h,f.symm⟩
    exact .inr e
  rintro (⟨p,h,f⟩|e)
  · exact .inl ⟨p,h,f.symm⟩
  exact .inr e

theorem based : v∈base B ↔ v=(0,1) ∨ v∈B ∧ 0<v.1 := by
  simp [base]

theorem det01 (a b : Nat) : det a b 0 1=a := by simp [det]
theorem fast_pos (f : a<q) (hb : 0<b) : 0 < det q 1 a b := by
  have := Nat.le_mul_of_pos_right q hb
  simp [det,←Int.natCast_mul]; omega
theorem fast_clean (f : a<q) (ha : 0<a) : det q 1 a b ≠ 0 := by
  by_cases e : 0<b
  · have := fast_pos f e;omega
  simp [show b=0 by omega,det,show a≠0 by omega];omega
theorem redPos {a b x y} (w : 0<det a b x y) : 0<a := by
  have : 0 ≤ (↑b:Int)*x := Int.mul_nonneg (by omega) (by omega)
  by_cases e : a=0
  · simp [det,e] at w;omega
  omega

theorem stretch (g : Side x y A B) (hx : 0<x) (hy : 0<y)
    (h : ∀ q∈S,x<q) : Side x y (boost S A) (base B) := by
  constructor
  · intro u hu
    rcases boosted.mp hu with ⟨p,v,rfl⟩|e
    · exact fast_pos (h _ v) hy
    exact g.1 _ e
  intro v hv
  rcases based.mp hv with rfl|e
  · rw [det01];exact Int.ofNat_pos.mpr hx
  exact g.2 _ e.1

theorem boost_clean (s : Side x y A B) (t : Tiny A z) (c : Clean A)
    (h : S.Nodup) (l : ∀ q∈S,z<q) : Clean (boost S A) := by
  have neq {q} (m : q∈S) {u} (e : u∈A) : wedge (q,1) u ≠ 0 :=
    fast_clean (by have := t _ e; have := l _ m;omega) (redPos (s.1 _ e))
  refine ⟨List.pairwise_append.mpr ⟨List.pairwise_map.mpr
    (List.Pairwise.imp (R:=fun a b => a≠b) (S:=fun a b : Nat => (a,1)≠(b,1)) (fun e eq => e (congrArg Prod.fst eq)) h),c.1,?_⟩,?_⟩
  · intro u m v e eq
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp m
    exact neq hq e (by rw [←eq];simp [wedge,det])
  intro u i v j f
  rcases boosted.mp i with ⟨p,a,rfl⟩|a <;>rcases boosted.mp j with ⟨q,b,rfl⟩|b
  · simp [wedge,det] at f; simp;omega
  · exact False.elim (neq a b f)
  · rw [wedge,flip_det] at f
    exact False.elim (neq b a (Int.neg_eq_zero.mp f))
  exact c.2 _ a _ b f

theorem base_clean (c : Clean B) : Clean (base B) := by
  refine ⟨List.nodup_cons.mpr ⟨by simp,List.Pairwise.filter _ c.1⟩,?_⟩
  intro u i v j f
  rcases based.mp i with rfl|a <;>rcases based.mp j with rfl|b
  · rfl
  · rw [wedge,flip_det,det01] at f;have := b.2;omega
  · rw [wedge,det01] at f;have := a.2;omega
  exact c.2 _ a.1 _ b.1 f

theorem base_cost (B : Row) : mass (base B)≤1+mass B ∧ (base B).length≤1+B.length := by
  have le : mass (B.filter fun v => decide (0<v.1))≤mass B := by
    induction B with
    | nil => exact Nat.le_refl _
    | cons b B ih =>
      rw [List.filter_cons];split <;>simp only [mass,List.map_cons,List.sum_cons] at *<;>omega
  have m := List.length_filter_le (fun v : Nat × Nat => decide (0<v.1)) B
  simp only [base,mass,List.map_cons,List.sum_cons,List.length_cons] at *
  omega

theorem boost_cost (h : ∀ p∈S,p≤z) :
    mass (boost S A) ≤ S.length*(z+1) +mass A := by
  induction S with
  | nil => simp [boost]
  | cons p S ih =>
    have m := ih fun _ e => h _ (List.mem_cons_of_mem _ e)
    have := h _ List.mem_cons_self
    simp only [boost,mass,List.map_cons,List.cons_append,List.sum_cons,List.length_cons,Nat.succ_mul] at m ⊢
    omega

end Fast
end ILR.Joint.Previsit
