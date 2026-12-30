import ILR.Bounds.WeightedFee

namespace ILR.Joint.Fees
open Free Spectrum Volume
variable {a b c d i j k l n m x y r s t p q Y : Nat} {A B : Row}
  {L S U V : List Nat} {f : Nat → Nat}

/-- Weighted cost for a separated determinant array, after deleting axes. -/
theorem array_bound (h:Clean n Y A B L) (s:Eligible n f (allDets A B)) :
    L.sum + A.length*B.length + ((allDets A B).map f).sum +
    n*smallest L.length ((allDets A B).map f) + Yc A*X B ≤
    X A*Yc B + L.length := by
  obtain ⟨x,y,side⟩ := h.cut
  have g := Nat.le_trans (det_budget _ _) (square_cost h.budget)
  have w := sorted_bound h.distinct (n:=n) (S:=allDets A B)
    (fun _ t => ⟨det_positive side _ t,by have:=below_sum t;omega⟩) h.contain s
  obtain ⟨l,v⟩ := det_sum side
  omega

def byMod (q d : Nat) := if q∣d then q-1 else 0

theorem byMod_ok (l : 1≤q) (u : q≤n) : Eligible n (byMod q) S := by
  intro d _
  by_cases z : q∣d
  · simp [byMod,z,Nat.sub_add_cancel l,u]
  simp only [byMod,if_neg z,Nat.zero_add,Nat.one_dvd,and_true]
  omega

def gcdFee (q d : Nat) := Nat.gcd d q - 1

theorem gcd_ok (l : 1≤q) (u : q≤n) : Eligible n (gcdFee q) S := by
  intro d _
  have w : 0<Nat.gcd d q := Nat.gcd_pos_of_pos_right _ l
  unfold gcdFee
  rw [Nat.sub_add_cancel w]
  exact ⟨Nat.le_trans (Nat.le_of_dvd l (Nat.gcd_dvd_right _ _)) u,Nat.gcd_dvd_left _ _⟩

def evenCells (S : List Nat) := (S.filter (fun d => decide (2∣d))).length

theorem even_count (S : List Nat) : (S.map (byMod 2)).sum=evenCells S := by
  induction S with
  | nil => rfl
  | cons d S ih =>
    rw [List.map_cons,List.sum_cons,ih]
    by_cases z : 2∣d <;> simp [evenCells,byMod,z,Nat.add_comm]

theorem even_lower (r : Nat) (S : List Nat) :
    evenCells S - (S.length-r) ≤ smallest r (S.map (byMod 2)) := by
  let W := S.map (byMod 2)
  let U := (asc W).take r
  let V := (asc W).drop r
  have e : (U++V).Perm W := by
    unfold U V asc
    rw [List.take_append_drop]
    exact List.mergeSort_perm _ _
  have p := perm_sum e
  rw [join_sum,show W.sum=evenCells S from even_count S] at p
  have v : V.length=S.length-r := by simp [V,W,asc]
  have vlow : ∀ x∈V,x≤1 := by
    intro x h
    have m := e.mem_iff.mp (List.mem_append_right U h)
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp m
    unfold byMod;split <;> omega
  have := deficit_low vlow
  rw [Nat.one_mul] at this
  change _ ≤ U.sum
  omega

theorem parity (h:Clean n Y A B L) (g:2≤n) :
    let E := evenCells (allDets A B)
    let spare := A.length*B.length-L.length
    L.sum + A.length*B.length + E + n*(E-spare) + Yc A*X B ≤
    X A*Yc B + L.length := by
  have z := array_bound h (byMod_ok (by decide) g)
  rw [even_count] at z
  have w := Nat.mul_le_mul_left n (even_lower L.length (allDets A B))
  obtain ⟨_,_,s⟩ := h.cut
  rw [(det_sum s).1] at w
  dsimp only
  omega

/-- Reduction-friendly lower certificate even for irreducible mergeSort. -/
theorem certificate (q : Nat) (h : r≤S.length) :
    q*r ≤ smallest r S + deficit q S := by
  let W := asc S
  let U := W.take r
  let V := W.drop r
  have e : (U++V).Perm S := by
    unfold U V W asc
    rw [List.take_append_drop]
    exact List.mergeSort_perm _ _
  have p : deficit q (U++V)=deficit q S := perm_sum (e.map _)
  have g : q*U.length ≤ U.sum + deficit q U := by
    generalize U = Z
    induction Z with
    | nil => simp
    | cons a Z ih =>
      simp only [List.length_cons,Nat.mul_succ,List.sum_cons,deficit,List.map_cons] at *
      omega
  rw [show U.length=r by simp [U,W,asc,Nat.min_eq_left h]] at g
  rw [←p,split_deficit]
  change _ ≤ U.sum + _
  omega

example : 1 ≤ smallest 3 [0,1,1,0,1] := by
  have z := certificate (S:=[0,1,1,0,1]) (r:=3) 1 (by decide)
  rw [show deficit 1 [0,1,1,0,1] = 2 by decide] at z
  omega

example : 2 ≤ smallest 3 ([6,5,2,4,3].map (gcdFee 6)) := by
  have z := certificate (S:=[6,5,2,4,3].map (gcdFee 6)) (r:=3) 1 (by decide)
  rw [show deficit 1 ([6,5,2,4,3].map (gcdFee 6)) = 1 by decide] at z
  omega

end ILR.Joint.Fees
