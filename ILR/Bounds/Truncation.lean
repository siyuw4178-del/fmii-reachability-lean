import ILR.Bounds.Balanced

namespace ILR.Joint.Free
variable {n t P D x y i j a b c d e f g h r s K H : Nat}
  {G : Graph n} {u v w z : Fin n} {S L : List (Fin n)} {A B M : Row}

theorem square_cost (sz : a+b≤n) : a*b ≤ n*n/4 := by
  have upper := Nat.mul_le_mul sz sz
  have low : 4*(a*b) ≤ (a+b)*(a+b) := by
    by_cases le : b≤a
    · have eq : b+(a-b)=a := by omega
      generalize h : a-b = k at eq
      rw [← eq]
      simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm];omega
    have eq : a+(b-a)=b := by omega
    generalize h : b-a = k at eq
    rw [← eq]
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm];omega
  omega

def differences (a b : Nat) (B : Row) :=
  B.map (fun q => (det a b q.1 q.2).toNat)

theorem differences_small (a b : Nat) (B : Row) :
    (differences a b B).sum ≤ (a+b)*mass B := by
  induction B with
  | nil => simp [differences,mass]
  | cons q B ih =>
    have le : (det a b q.1 q.2).toNat≤(a+b)*(q.1+q.2) := by
      have := Nat.mul_le_mul (show a≤a+b by omega) (show q.2≤q.1+q.2 by omega)
      unfold det;rw [← Int.ofNat_mul,← Int.ofNat_mul];omega
    have eq : mass (q::B) = q.1+q.2+mass B := by simp [mass]
    rw [eq,Nat.mul_add]
    exact Nat.add_le_add le ih

def allDets (A B : Row) :=
  A.flatMap (fun p => differences p.1 p.2 B)

private theorem det_join_sum (S T : List Nat) : (S++T).sum = S.sum+T.sum := by
  induction S with
  | nil => simp
  | cons u S ih => simp [ih,Nat.add_assoc]

theorem det_budget (A B : Row) : (allDets A B).sum ≤ mass A*mass B := by
  induction A with
  | nil => simp [allDets,mass]
  | cons p A ih =>
    have eq : mass (p::A) = p.1+p.2+mass A := by simp [mass]
    rw [eq,Nat.add_mul]
    change (differences p.1 p.2 B ++ allDets A B).sum ≤ _
    rw [det_join_sum]
    exact Nat.add_le_add (differences_small _ _ _) ih

theorem det_positive (h : Side x y A B) (p : Nat) (mem : p∈allDets A B) : 0<p := by
  obtain ⟨u,hu,f⟩ := List.mem_flatMap.mp mem
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp f
  have := cut_increasing (strict_length (h.1 _ hu)).1 (strict_length (h.2 _ hv)).2
    (h.1 _ hu) (h.2 _ hv)
  omega

theorem bind_cross (h : Side x y A B) (pay : ∀ p∈allDets A B, p ∣ P) :
    Across A B P := by
  intro a b c d ha hb
  have f : 0<det a b c d := cut_increasing (strict_length (h.1 _ ha)).1
    (strict_length (h.2 _ hb)).2 (h.1 _ ha) (h.2 _ hb)
  have dv := Int.ofNat_dvd.mpr (pay (det a b c d).toNat
    (List.mem_flatMap.mpr ⟨(a,b),ha,List.mem_map.mpr ⟨(c,d),hb,rfl⟩⟩))
  rwa [Int.toNat_of_nonneg (Int.le_of_lt f)] at dv

theorem landau_cut (n : Nat) : CutEnvelope n (landau (n*n/4)) := by
  intro x y A B sz h
  obtain ⟨P,hp,le,pay⟩ := (landau_spec (n*n/4)).1 (allDets A B)
    (Nat.le_trans (det_budget A B) (square_cost sz)) (det_positive h)
  exact ⟨P,hp,le,bind_cross h pay⟩

theorem cut_landau (n : Nat) : cutValue n ≤ landau (n*n/4) :=
  (cut_spec n).2 _ (landau_cut n)

def truncCost (n Y : Nat) := (n*n)^(n*n/(4*(Y+1)))*period Y

theorem trunc_envelope (hn : 0<n) (Y : Nat) : LandauEnvelope (n*n/4) (truncCost n Y) := by
  intro M l small
  obtain ⟨N,j,h,tot,sz,pay⟩ := edge_blocks Y l small
  have exp := (Nat.le_div_iff_mul_le (show 0<Y+1 by omega)).mpr (Nat.le_trans tot l)
  rw [Nat.div_div_eq_div_mul] at exp
  have f := Nat.pow_le_pow_left (show n*n/4 ≤ n*n by omega) j
  have cost := Nat.le_trans (Nat.le_trans sz f) (Nat.pow_le_pow_right (Nat.mul_pos hn hn) exp)
  exact ⟨_,Nat.mul_pos h (period_pos _),Nat.mul_le_mul_right _ cost,pay⟩

theorem trunc_cut (hn : 0<n) (Y : Nat) : CutEnvelope n (truncCost n Y) := by
  intro x y A B sz h
  obtain ⟨P,hp,le,pay⟩ := trunc_envelope hn Y (allDets A B)
    (Nat.le_trans (det_budget A B) (square_cost sz)) (det_positive h)
  exact ⟨P,hp,le,bind_cross h pay⟩

theorem cut_upper (hn : 0<n) (Y : Nat) : cutValue n ≤ truncCost n Y :=
  (cut_spec n).2 _ (trunc_cut hn Y)

/-- An entirely explicit graph-independent test horizon. -/
def finiteLimit (n t k j Y : Nat) :=
  cap n t (sumCost n k (truncCost n Y) (edgeCost n j))

theorem finite_iff {m : Nat} (hn : 0<n) (ht : 0<t) (sc : SCCBound G t)
    (k j Y : Nat) (U : Inputs n m) :
    LocallyReachable G U ↔ IsReachableIn G U (finiteLimit n t k j Y) :=
  edge_iff sc ht ((trunc_cut hn Y).edge_budget (charge_edge hn j) hn k sc) U

theorem finite_all {m : Nat} (hn : 0<n) (G : Graph n) (U : Inputs n m) (k j Y : Nat) :
    LocallyReachable G U ↔ IsReachableIn G U (finiteLimit n n k j Y) :=
  finite_iff hn hn (all_scc G) k j Y U

end ILR.Joint.Free
