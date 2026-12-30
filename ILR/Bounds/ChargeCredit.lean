import ILR.Bounds.ChargeMachine
/-! Remove one maximum after deduplication. Its length pays for the
entire discrepancy between true and discounted costs. -/
namespace ILR.Joint.Charge
open Free Reinvest Fusion
variable {a b c d i j k l m n p q r s t x y z h K Q D R L P : Nat}
  {U V U' V' X Y Z : List Nat} {A B C E M A' B' M' : Row} {G : Graph n} {u v w : Fin n} {S S' T : List (Fin n)}
open Bridge (square cube cut_floor cut_pos absolute absolute_bound largeRow big_cost row_charge)
open Kink.Thin (x_pos y_pos axis)
open Direct (bits mulbits powUp changePow doublePow)



private theorem width (h : X.Nodup) (sub : X⊆Y) : X.length≤Y.length := by
  induction X generalizing Y with
  | nil => simp
  | cons t X ih =>
    obtain ⟨notin,nd⟩ := List.nodup_cons.mp h
    have : X ⊆ Y.erase t := by
      intro w hw
      have ne : w≠t := by intro e; subst w; contradiction
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem _ hw))
    have s := ih nd this
    have mem := sub (List.mem_cons_self)
    have := List.length_pos_of_mem mem
    rw [List.length_erase_of_mem mem] at s
    rw [List.length_cons];omega

private theorem running (hn : 0<n) (hi : ∀d∈Y,0<d ∧ d≤n) :
    ∃h V,0<h ∧ h≤n ∧ V.Nodup ∧ (∀d∈V,0<d ∧ d<h) ∧ (∀d∈Y,d=h ∨ d∈V) ∧
      rent V+(h-1)≤rent Y := by
  induction Y with
  | nil => exact ⟨1,[],by decide,hn,by simp,by simp,by simp,by simp [rent]⟩
  | cons d Y ih =>
    obtain ⟨h,V,hp,hn',nd,less,mem,le⟩ := ih (fun _ i => hi _ (List.mem_cons_of_mem _ i))
    obtain ⟨dp,dn⟩ := hi _ List.mem_cons_self
    rw [rent_cons]
    by_cases g : d=h ∨ d∈V
    · refine ⟨h,V,hp,hn',nd,less,?_,by omega⟩
      intro u i
      rcases List.mem_cons.mp i with rfl|i
      · exact g
      exact mem _ i
    by_cases c : d<h
    · refine ⟨h,d::V,hp,hn',List.nodup_cons.mpr ⟨fun z => g (.inr z),nd⟩,?_,?_,
        by rw [rent_cons];omega⟩
      · intro u i
        rcases List.mem_cons.mp i with rfl|i
        · exact ⟨dp,c⟩
        exact less _ i
      intro u i
      rcases List.mem_cons.mp i with rfl|i
      · exact .inr List.mem_cons_self
      exact (mem _ i).imp_right (List.mem_cons_of_mem _)
    have cut : h<d := by have : d≠h := fun z => g (.inl z);omega
    have skip : h∉V := fun i => Nat.lt_irrefl _ (less _ i).2
    refine ⟨d,h::V,dp,dn,List.nodup_cons.mpr ⟨skip,nd⟩,?_,?_,by rw [rent_cons];omega⟩
    · intro u i
      rcases List.mem_cons.mp i with rfl|i
      · exact ⟨hp,cut⟩
      have := less _ i;omega
    intro u i
    rcases List.mem_cons.mp i with rfl|i
    · exact .inl rfl
    exact .inr (List.mem_cons.mpr (mem _ i))

theorem credit (hn : 0<n) (hi : ∀d∈Y,0<d ∧ d≤n) :
    ∃h,∃ V : List Nat,0<h ∧ h≤n ∧ V.sum≤rent Y ∧ (∀d∈V,0<d) ∧ ∀d∈Y,d=h ∨ d∈V := by
  obtain ⟨h,V,p,q,m,l,s,k⟩ := running hn hi
  refine ⟨h,V,p,q,?_,fun _ e => (l _ e).1,s⟩
  have ld : (0::V).Nodup := List.nodup_cons.mpr ⟨fun e => Nat.lt_irrefl _ (l _ e).1,m⟩
  have sub : 0::V⊆List.range h := by
    intro i u
    rw [List.mem_range]
    rcases List.mem_cons.mp u with rfl|u
    · exact p
    exact (l _ u).2
  have less := width ld sub
  rw [List.length_range,List.length_cons] at less
  have eq : ∀ X : List Nat,(∀i∈X,0<i) → X.sum=rent X+X.length := by
    intro X
    induction X with
    | nil => simp [rent]
    | cons i L ih =>
      intro f
      have := f _ List.mem_cons_self
      rw [rent_cons,List.length_cons,List.sum_cons,ih (fun _ j => f _ (List.mem_cons_of_mem _ j))]
      omega
  have := eq V (fun _ j => (l _ j).1);omega

def redAxis (X : List Nat) : Row := X.map (fun i => (i,0))
def blueAxis (X : List Nat) : Row := X.map (fun i => (0,i))

theorem red_length (X : List Nat) : mass (redAxis X)=X.sum := by
  induction X with
  | nil => rfl
  | cons i X ih => simp only [redAxis,mass,List.map_cons,List.sum_cons] at *;omega

theorem blue_length (X : List Nat) : mass (blueAxis X)=X.sum := by
  induction X with
  | nil => rfl
  | cons i X ih => simp only [blueAxis,mass,List.map_cons,List.sum_cons] at *;omega

theorem extend_side (side : Side x y A B) (hx : 0<x) (hy : 0<y)
    (rx : ∀a∈X,0<a) (by' : ∀b∈Y,0<b) : Side x y (A++redAxis X) (B++blueAxis Y) := by
  constructor
  · intro w i
    rcases List.mem_append.mp i with j|j
    · exact side.1 _ j
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp j
    have := Nat.mul_pos (rx _ ha) hy
    simp only [det,←Int.ofNat_mul,Nat.zero_mul];omega
  intro w i
  rcases List.mem_append.mp i with j|j
  · exact side.2 _ j
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp j
  have := Nat.mul_pos hx (by' _ hb)
  simp only [det,←Int.ofNat_mul,Nat.mul_zero];omega
end ILR.Joint.Charge
