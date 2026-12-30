import ILR.Bounds.Primitive
/-! A signed pigeonhole approximation, keeping the multiplier positive. -/
namespace ILR.Joint.Reinvest
open Free
variable {a b c d i j k l m n p q r s t u v x y z h K Q D R L P : Nat} {A B C E M : Row}

private theorem map_nd (f : Nat→Nat) (T : List Nat) (nd : T.Nodup)
    (inj : ∀ i∈T,∀ j∈T,f i=f j → i=j) : (T.map f).Nodup := by
  induction T with
  | nil => exact .nil
  | cons a T ih =>
    obtain ⟨g,h⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih h (fun _ i _ j => inj _ (List.mem_cons_of_mem _ i) _ (List.mem_cons_of_mem _ j))⟩
    intro z
    obtain ⟨b,l,e⟩ := List.mem_map.mp z
    exact g ((inj _ (List.mem_cons_of_mem _ l) _ List.mem_cons_self e) ▸ l)

theorem collide (f : Nat→Nat) (bound : ∀i, i≤k → f i<k) :
    ∃i j, j<i ∧ i≤k ∧ f j=f i := by
  apply Classical.byContradiction
  intro z
  have t : ((List.range (k+1)).map f).Nodup := by
    apply map_nd _ _ List.nodup_range
    intro i p j q h
    have := List.mem_range.mp p
    have := List.mem_range.mp q
    by_cases a : i<j
    · exact (z ⟨_,_,a,by omega,h⟩).elim
    by_cases b : j<i
    · exact (z ⟨_,_,b,by omega,h.symm⟩).elim
    omega
  have sub : (List.range (k+1)).map f⊆List.range k := by
    intro p u
    obtain ⟨w,j,rfl⟩ := List.mem_map.mp u
    exact List.mem_range.mpr (bound _ (Nat.le_of_lt_succ (List.mem_range.mp j)))
  have := Spectrum.len_sub t sub
  simp at this;omega

theorem differ (e : p/k=q/k) (hk : 0<k) : p<q+k ∧ q<p+k := by
  have h := Nat.mod_add_div p k
  have i := Nat.mod_add_div q k
  rw [e] at h
  have := Nat.mod_lt p hk
  have := Nat.mod_lt q hk
  omega

theorem signed (hr : 64≤r) (hd : 0<D) (sz : D<4*(r*r)) (big : 256*r≤z) :
    ∃a m, 0<a ∧ 4*a≤r ∧ 0<m ∧ a*z<m*D+32*r ∧ m*D<a*z+32*r := by
  have bound (i : Nat) (_ : i≤r/4) : i*z%D/(32*r)<r/4 := by
    rw [Nat.div_lt_iff_lt_mul (by omega : 0<32*r),Nat.mul_left_comm (r/4)]
    have h := Nat.mul_le_mul_right r (show r≤8*(r/4) by omega)
    rw [Nat.mul_assoc] at h
    have := Nat.mod_lt (i*z) hd
    omega
  obtain ⟨i,j,ij,u,e⟩ := collide _ bound
  obtain ⟨l,f⟩ := differ e (by omega)
  have g := Nat.mod_add_div (i*z) D
  have t := Nat.mod_add_div (j*z) D
  let a := i-j
  have ap : 0<a := by unfold a;omega
  have az := Nat.le_mul_of_pos_left z ap
  have eq : i*z=j*z+a*z := by rw [←Nat.add_mul,show j+a=i by unfold a;omega]
  have hi : j*z/D<i*z/D := by
    apply Nat.lt_of_not_ge
    intro h
    have := Nat.mul_le_mul_left D h
    omega
  let m := i*z/D-j*z/D
  have im : D*(i*z/D)=D*(j*z/D)+m*D := by
    rw [Nat.mul_comm m,←Nat.mul_add,show j*z/D+m=i*z/D by unfold m;omega]
  exact ⟨a,m,ap,by unfold a;omega,by unfold m;omega,by omega,by omega⟩

theorem dyadic (hr : 0<r) : 2^r.log2≤r ∧ r<2*2^r.log2 :=
  ⟨(Nat.le_log2 (by omega)).mp (Nat.le_refl _),
   by simpa only [Nat.pow_succ,Nat.mul_comm] using (Nat.lt_log2_self (n:=r))⟩

theorem step (e : 4*a≤r) (ap : 0<a) :
    ∃ i, 4*(a*2^i)≤r ∧ r<8*(a*2^i) := by
  have y : 1≤r/(4*a) := (Nat.le_div_iff_mul_le (by omega : 0<4*a)).mpr (by omega)
  obtain ⟨j,l⟩ := dyadic y
  rw [Nat.le_div_iff_mul_le (by omega : 0<4*a),Nat.mul_comm,Nat.mul_assoc] at j
  rw [Nat.div_lt_iff_lt_mul (by omega : 0<4*a),Nat.mul_comm,Nat.mul_left_comm _ 2,
    Nat.mul_assoc] at l
  exact ⟨_,j,by omega⟩

end ILR.Joint.Reinvest
