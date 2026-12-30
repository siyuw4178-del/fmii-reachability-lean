import ILR.Bounds.EdgeBudget

namespace ILR.Joint.Free
variable {n t B P D x y i j a b c d e f g h r s : Nat}
  {G : Graph n} {u v w z : Fin n} {S L : List (Fin n)}

private theorem pick_size (p : Fin n → Bool) (S : List (Fin n)) :
    (S.filter p).length + (S.filter (fun x => !(p x))).length = S.length := by
  induction S with
  | nil => rfl
  | cons w S ih => cases h : p w <;> simp [List.filter,h] <;> omega

private theorem pick_sub (h : L.Nodup) (sub : L ⊆ S) : L.length ≤ S.length := by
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

def Round (G : Graph n) (u : Fin n) (a b : Nat) (L : List (Fin n)) :=
  ∃ p q i j v, Trace G u p q v L ∧ L.Nodup ∧ Edge G v u i j ∧ a=p+i ∧ b=q+j

theorem Round.circuit (c : Round G u a b L) : Circuit G u a b := by
  obtain ⟨p,q,i,j,v,h⟩ := c
  exact ⟨p,q,i,j,v,L,h⟩

theorem Round.size (c : Round G u a b L) : L.Nodup ∧ L.length = a+b := by
  obtain ⟨p,q,i,j,v,tr,nd,edge,rfl,rfl⟩ := c
  refine ⟨nd,?_⟩
  have len : L.length = p+q+1 := by
    clear edge nd
    induction tr with
    | start => rfl
    | step _ e ih => have := e.length; rw [List.length_cons]; omega
  have := edge.length; omega

theorem Round.visit (c : Round G u a b L) (hw : w∈L) :
    ∃ i j x y, Walk G (single u) i j w ∧ Walk G (single w) x y u ∧
      a=i+x ∧ b=j+y := by
  obtain ⟨_,_,_,_,_,tr,nd,edge,rfl,rfl⟩ := c
  obtain ⟨_,_,_,_,_,_,f,_,_,g,_,_,h,k⟩ := tr.both nd hw
  exact ⟨_,_,_,_,f.walk,edge.append g.walk,by omega,by omega⟩

theorem weld_at (sc : SCCBound G t) (p : Round G u a b L) (q : Round G v c d S)
    (hw : w∈L) (hw' : w∈S) (par : det a b c d=0) (pd : c+d ∣ P) :
    Weld G t P u a b := by
  obtain ⟨i,j,x,y,go,back,ri,rj⟩ := p.visit hw
  obtain ⟨e,f,g,h,go',back',re,rf⟩ := q.visit hw'
  refine ⟨c,d,(q.circuit.size sc).2,par,pd,?_⟩
  intro l
  have rr : Walk G (single w) c d w := by
    rw [show c=g+e by omega,show d=h+f by omega];exact join back' go'
  rw [show a+c*l=i+c*l+x by omega,show b+d*l=j+d*l+y by omega]
  exact join (join go (repeatWalk rr l)) back

/-- The selected strip circuits are vertex-disjoint, so their lengths
    (not their number of possible locations) cost at most the state count. -/
def Cover (G : Graph n) (t D x y : Nat) (S : List (Fin n)) :=
  ∃ M : List Nat, M.sum ≤ S.length ∧ (∀ m∈M, 0<m) ∧
    ∀ P, (∀ m∈M, m ∣ P) → ∀ u a b L, Round G u a b L → L ⊆ S →
      Strip D a b x y → Weld G t P u a b

theorem pick_border (sc : SCCBound G t) (par : ParallelAt G D x y) (S : List (Fin n)) :
    Cover G t D x y S := by
  suffices ∀ k : Nat, ∀ L : List (Fin n), L.length≤k → Cover G t D x y L from
    this S.length S (Nat.le_refl _)
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro T tk
    by_cases ok : ∃ v c d K, Round G v c d K ∧ K ⊆ T ∧ Strip D c d x y
    · obtain ⟨v,c,d,K,q,sub,strip⟩ := ok
      let b := fun w => K.contains w
      let R := T.filter (fun w => !(b w))
      have less : c+d + R.length ≤ T.length := by
        have i : K⊆T.filter b := by
          intro w hw
          exact List.mem_filter.mpr ⟨sub hw,by simpa [b] using hw⟩
        have := pick_sub q.size.1 i
        have := q.size.2
        have eq : (T.filter b).length + R.length = T.length := pick_size b T
        omega
      have := (q.circuit.size sc).1
      obtain ⟨M,le,pos,cover⟩ := ih R.length (by omega) R (Nat.le_refl _)
      refine ⟨(c+d)::M,by rw [List.sum_cons];omega,?_,?_⟩
      · intro m hm
        rcases List.mem_cons.mp hm with rfl|h
        · assumption
        exact pos _ h
      intro P pd u a b' L p sub' stripe
      by_cases over : ∃ w∈L, w∈K
      · obtain ⟨w,h,h'⟩ := over
        exact weld_at sc p q h h' (par _ _ _ _ _ _ p.circuit q.circuit stripe strip)
          (pd _ List.mem_cons_self)
      · refine cover P (fun m h => pd m (List.mem_cons_of_mem _ h)) u a b' L p ?_ stripe
        intro w hw
        have hn : w∉K := fun z => over ⟨w,hw,z⟩
        exact List.mem_filter.mpr ⟨sub' hw,by simp [b,hn]⟩
    exact ⟨[],by simp,by simp,fun _ _ u a b L p s h => (ok ⟨u,a,b,L,p,s,h⟩).elim⟩

end ILR.Joint.Free
