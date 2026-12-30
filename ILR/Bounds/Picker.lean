import ILR.Bounds.RemoteCut

namespace ILR.Joint.Free
variable {n t B P D x y i j a b c d e f g h r s : Nat}
  {G : Graph n} {u v w z : Fin n} {S L : List (Fin n)}

theorem Same.refl (G : Graph n) (u : Fin n) : Same G u u := ⟨.refl _ _,.refl _ _⟩
theorem Same.symm (h : Same G u v) : Same G v u := ⟨h.2,h.1⟩
theorem Same.trans (h : Same G u v) (g : Same G v w) : Same G u w :=
  ⟨h.1.trans g.1,g.2.trans h.2⟩

def Closed (G : Graph n) (S : List (Fin n)) :=
  ∀ u∈S, ∀ v, Same G u v → v∈S

private theorem split_size (p : Fin n → Bool) (S : List (Fin n)) :
    (S.filter p).length + (S.filter (fun x => !(p x))).length = S.length := by
  induction S with
  | nil => rfl
  | cons w S ih => cases h : p w <;> simp [List.filter,h] <;> omega

/-- Partition into one SCC and a closed remainder. The disjointness
    charge counts vertices, not the number of walks. -/
theorem split_scc (cl : Closed G S) (h : w∈S) :
    ∃ A L : List (Fin n), (∀ u, u∈A ↔ Same G w u) ∧ Closed G L ∧
      (∀ u∈S, u∈A ∨ u∈L) ∧ A.length+L.length=S.length ∧ 0<A.length := by
  classical
  let p := fun u => decide (Same G w u)
  have gm : ∀ u, u∈S.filter p ↔ Same G w u := by
    intro u
    simp only [List.mem_filter,p,decide_eq_true_eq]
    exact ⟨fun e => e.2,fun e => ⟨cl _ h _ e,e⟩⟩
  refine ⟨_,_,gm,?_,?_,split_size p S,List.length_pos_of_mem ((gm w).mpr (.refl _ _))⟩
  · intro u hu v f
    simp [p] at hu ⊢
    exact ⟨cl _ hu.1 _ f,fun e => hu.2 (e.trans f.symm)⟩
  · intro u hu
    simp [p,hu]
    exact Classical.em _

private theorem len_sub (h : L.Nodup) (sub : L ⊆ S) : L.length ≤ S.length := by
  induction L generalizing S with
  | nil => simp
  | cons t L ih =>
    obtain ⟨notin,nd⟩ := List.nodup_cons.mp h
    have : L ⊆ S.erase t := by
      intro w hw
      have ne : w≠t := by intro e; subst w; contradiction
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem _ hw))
    have s := ih nd this
    have mem := sub (List.mem_cons_self)
    have := List.length_pos_of_mem mem
    rw [List.length_erase_of_mem mem] at s
    rw [List.length_cons]
    omega

theorem loop_size (eq : ∀ z, z∈L ↔ Same G w z) (hu : u∈L) (c : Circuit G u a b) :
    0<a+b ∧ a+b≤L.length := by
  obtain ⟨p,q,i,j,v,K,f,nd,e,rfl,rfl⟩ := c
  have l := e.length
  have len : K.length=p+q+1 := by
    clear nd e
    induction f with
    | start => rfl
    | step _ e ih => have := e.length; rw [List.length_cons]; omega
  have sub : K ⊆ L := by
    intro z hz
    obtain ⟨_,_,_,_,_,_,h,_,_,g,_⟩ := f.both nd hz
    exact (eq z).mpr (((eq u).mp hu).trans ⟨⟨_,_,h.walk⟩,⟨_,_,e.append g.walk⟩⟩)
  have := len_sub nd sub
  omega

theorem cut_increasing (p : 0<a+b) (q : 0<c+d)
    (left : 0<det a b x y) (right : 0<det x y c d) : 0 < det a b c d := by
  have h := orientation a b x y c d
  have el := Int.mul_pos (show 0<(c:Int)+d by omega) left
  have er := Int.mul_pos (show 0<(a:Int)+b by omega) right
  apply Classical.byContradiction;intro e
  have := Int.mul_le_mul_of_nonneg_left (show det a b c d ≤ 0 by omega)
    (show 0 ≤ (x:Int)+y by omega)
  rw [Int.mul_zero] at this;omega

end ILR.Joint.Free
