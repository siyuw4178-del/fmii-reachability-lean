import ILR.Bounds.Periods

/-! No Euler flow or SCC oracle: decompose the actual walk online.
    Keep a prefix which has visited each anchor, and a simple suffix
    containing only anchors. A repeated suffix state closes a short
    loop; a fresh anchor freezes the whole suffix. -/
namespace ILR.Joint
variable {n i j a b x y p q : Nat} {u v w z : Fin n}
         {G : Graph n} {U : Support n} {L S : List (Fin n)}

theorem join (f : Walk G U x y u) (g : Walk G (single u) i j v) :
    Walk G U (x+i) (y+j) v := by
  induction g with
  | @start t h =>
    have : t=u := by simpa [single] using h
    rw [this]; exact f
  | red _ e ih => rw [← Nat.add_assoc]; exact .red ih e
  | blue _ e ih => rw [← Nat.add_assoc]; exact .blue ih e

theorem self (G : Graph n) (u : Fin n) : Walk G (single u) 0 0 u :=
  .start (by simp [single])

private theorem nodup_size (h : L.Nodup) (sub : L ⊆ S) : L.length ≤ S.length := by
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

theorem size (h : L.Nodup) : L.length ≤ n := by
  have sub : L ⊆ List.finRange n := by intro w _; simp [List.finRange]
  simpa using nodup_size h sub

inductive Edge (G : Graph n) (u v : Fin n) : Nat → Nat → Prop where
  | red : G.red u v = true → Edge G u v 1 0
  | blue : G.blue u v = true → Edge G u v 0 1

theorem Edge.length (h : Edge G u v i j) : i+j=1 := by cases h <;> rfl

theorem Edge.append (h : Edge G u v i j) (f : Walk G U x y u) :
    Walk G U (x+i) (y+j) v := by
  cases h with
  | red h => exact .red f h
  | blue h => exact .blue f h

/-- Reversed vertex list, including both ends of the suffix. -/
inductive Trace (G : Graph n) (u : Fin n) :
    Nat → Nat → Fin n → List (Fin n) → Prop where
  | start : Trace G u 0 0 u [u]
  | step {x y v w L i j} : Trace G u x y v L → Edge G v w i j →
      Trace G u (x+i) (y+j) w (w::L)

theorem Trace.walk (f : Trace G u x y v L) : Walk G (single u) x y v := by
  induction f with
  | start => exact self _ _
  | step _ e ih => exact e.append ih

theorem Trace.short (f : Trace G u x y v L) (nd : L.Nodup) : x+y+1≤n := by
  have len : L.length=x+y+1 := by
    clear nd
    induction f with
    | start => rfl
    | step _ e ih => have := e.length; rw [List.length_cons]; omega
  rw [← len]; exact size nd

theorem Trace.cut (f : Trace G u x y v L) (nd : L.Nodup) (wL : w∈L) :
    ∃ p q a b K, Trace G u p q w K ∧ K.Nodup ∧ K ⊆ L ∧
      Walk G (single w) a b v ∧ x=p+a ∧ y=q+b := by
  induction f with
  | start =>
    have : w=u := by simpa using wL
    subst w
    exact ⟨0,0,0,0,_,.start,nd,fun _ h => h,self _ _,rfl,rfl⟩
  | @step x y v t L i j z e ih =>
    rcases List.mem_cons.mp wL with eq|mem
    · subst w
      exact ⟨_,_,0,0,_,z.step e,nd,fun _ h => h,self _ _,rfl,rfl⟩
    obtain ⟨p,q,a,b,K,h,nd',sub,g,ux,uy⟩ := ih (List.nodup_cons.mp nd).2 mem
    exact ⟨_,_,_,_,_,h,nd',List.subset_cons_of_subset t sub,e.append g,by omega,by omega⟩

end ILR.Joint
