import ILR.Bounds.Coordinates

namespace ILR.Joint.Volume
open Free Spectrum
variable {a b c d i j k l n m x y r s t p q Y : Nat} {A B : Row} {L S : List Nat}

theorem Clean.costs (h : Clean n Y A B L) :
    L.length≤A.length*B.length ∧
    A.length≤Yc A ∧ B.length≤X B ∧ X A+Yc A+X B+Yc B ≤ n ∧
    L.sum + (A.length*B.length-L.length) + Yc A*X B ≤ X A*Yc B := by
  obtain ⟨x,y,s⟩ := h.cut
  have g := Nat.le_trans (det_budget _ _) (square_cost h.budget)
  have b := label_sum h.distinct (n:=n) (S:=allDets A B)
    (fun _ f => ⟨det_positive s _ f,by have:=below_sum f;omega⟩) h.contain
  obtain ⟨l,v⟩ := det_sum s
  refine ⟨by omega,coord_le _ h.left,coord_le _ h.right,?_,by omega⟩
  rw [add_rows,Nat.add_assoc,add_rows]
  exact h.budget

theorem Clean.capacity (h : Clean n Y A B L) :
    4*L.length ≤ (Yc A+X B)*(Yc A+X B) ∧
    4*(L.sum+L.length) ≤ (n-(Yc A+X B))*(n-(Yc A+X B)) ∧ Yc A+X B≤n := by
  obtain ⟨z,t,u,v,w⟩ := h.costs
  have a := Nat.le_trans z (Nat.mul_le_mul t u)
  have b := square_cost (Nat.le_refl (Yc A+X B))
  have c := square_cost (show X A+Yc B ≤ n-(Yc A+X B) by omega)
  omega

/-- If t≤ceil(2√r), the volume inequality remains valid. In particular,
    one can choose the largest t with (t-1)^2 < 4r. -/
theorem Clean.volume (h : Clean n Y A B L) (q : (t-1)*(t-1)<4*L.length) :
    t≤n ∧ 4*(L.sum+L.length) ≤ (n-t)*(n-t) := by
  obtain ⟨a,b,c⟩ := h.capacity
  have le : t≤Yc A+X B := by
    apply Nat.le_of_not_lt
    intro e
    have f : Yc A+X B ≤ t-1 := by omega
    have := Nat.mul_le_mul f f
    omega
  have l : n-(Yc A+X B) ≤ n-t := by omega
  exact ⟨by omega,Nat.le_trans b (Nat.mul_le_mul l l)⟩

def deficit (q : Nat) (L : List Nat) := (L.map (q-·)).sum

theorem erase_deficit (h : p∈L) (q : Nat) :
    deficit q (L.erase p)+(q-p) = deficit q L := by
  induction L with
  | nil => contradiction
  | cons a L ih =>
    by_cases e : a=p
    · subst a; simp [deficit,Nat.add_comm]
    have := ih ((List.mem_cons.mp h).resolve_left (Ne.symm e))
    have g : (a==p) = false := by simp [e]
    simp [deficit,List.erase,g] at *
    omega

theorem sum_deficit (h : L.Nodup) (g : ∀ p∈L, p<q → p∈S) :
    q*L.length ≤ L.sum + deficit q S := by
  induction L generalizing S with
  | nil => simp
  | cons p L ih =>
    obtain ⟨w,nd⟩ := List.nodup_cons.mp h
    rw [List.sum_cons,List.length_cons,Nat.mul_succ]
    by_cases b : p<q
    · have f : ∀ t∈L, t<q → t∈S.erase p := by
        intro t e u
        have ne : t≠p := by intro eq;subst t;contradiction
        exact (List.mem_erase_of_ne ne).mpr (g _ (List.mem_cons_of_mem _ e) u)
      have := ih nd f
      have := erase_deficit (g _ List.mem_cons_self b) q;omega
    have := ih nd (S:=S) (fun _ e => g _ (List.mem_cons_of_mem _ e));omega

end ILR.Joint.Volume
