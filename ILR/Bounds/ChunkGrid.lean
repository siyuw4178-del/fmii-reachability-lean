import ILR.Bounds.FillSquare

namespace ILR.Joint.Bridge
open Free
variable {a b c d i j k l n m x y r s t : Nat} {A B : Row}

def Tiny (A : Row) (q : Nat) := ∀ p∈A, p.1+p.2≤q

def Fee (f : Nat × Nat → Nat × Nat → Nat) (A B : Row) (K : Nat) :=
  ∃ P, 0<P ∧ P≤K ∧ ∀ u∈A, ∀ v∈B, f u v∣P

variable {f : Nat × Nat → Nat × Nat → Nat} {C D : Row} {K H p q : Nat}

theorem Fee.flip (h : Fee f A B K) : Fee (fun v u => f u v) B A K := by
  obtain ⟨P,pos,b,z⟩ := h
  exact ⟨P,pos,b,fun _ e _ g => z _ g _ e⟩

theorem Fee.join (h : Fee f C B K) (g : Fee f D B H) (m : A⊆C++D) : Fee f A B (K*H) := by
  obtain ⟨P,pos,b,z⟩ := h
  obtain ⟨Q,pos',b',z'⟩ := g
  refine ⟨P*Q,Nat.mul_pos pos pos',Nat.mul_le_mul b b',?_⟩
  intro u a v b
  rcases List.mem_append.mp (m a) with e|e
  · exact Nat.dvd_trans (z _ e _ b) (Nat.dvd_mul_right _ _)
  exact Nat.dvd_trans (z' _ e _ b) (Nat.dvd_mul_left _ _)

theorem split_piece (small : Tiny A q) (l : q ≤ mass A) :
    ∃ C D, C⊆A ∧ D⊆A ∧ A⊆C++D ∧ q≤mass C ∧ mass C≤2*q ∧ mass C+mass D=mass A := by
  induction A with
  | nil =>
    refine ⟨[],[],by simp,by simp,by simp,l,by simp [mass],by simp [mass]⟩
  | cons p A ih =>
    have e : mass (p::A) = p.1+p.2+mass A := by simp [mass]
    have u := small _ List.mem_cons_self
    by_cases b : q≤mass A
    · obtain ⟨C,D,x,y,z,a,c,d⟩ := ih (fun _ h => small _ (List.mem_cons_of_mem _ h)) b
      refine ⟨C,p::D,List.subset_cons_of_subset _ x,List.cons_subset_cons _ y,?_,a,c,?_⟩
      · intro t g
        rcases List.mem_cons.mp g with rfl|h
        · exact List.mem_append.mpr (.inr List.mem_cons_self)
        rcases List.mem_append.mp (z h) with h|h
        · exact List.mem_append.mpr (.inl h)
        exact List.mem_append.mpr (.inr (List.mem_cons_of_mem _ h))
      have f : mass (p::D) = p.1+p.2+mass D := by simp [mass]
      omega
    exact ⟨p::A,[],by simp,by simp,by simp,l,by omega,by simp [mass]⟩

theorem chunks (small : Tiny A q) (hk : 0<K) (len : mass A≤(r+1)*q)
    (pay : ∀ C, C⊆A → mass C≤2*q → Fee f C B K) : Fee f A B (K^(r+1)) := by
  induction r generalizing A with
  | zero =>
    rw [Nat.pow_one]
    rw [Nat.one_mul] at len
    exact pay _ (fun _ h => h) (by omega)
  | succ r ih =>
    rw [Nat.succ_mul] at len
    by_cases b : q≤mass A
    · obtain ⟨C,D,x,y,z,a,c,d⟩ := split_piece small b
      have h := ih (A:=D) (fun _ m => small _ (y m)) (by omega)
        (fun _ e => pay _ (fun _ m => y (e m)))
      rw [Nat.pow_succ, Nat.mul_comm (K^(r+1))]
      exact (pay _ x c).join h z
    obtain ⟨P,p,t,g⟩ := pay A (fun _ h => h) (by omega)
    exact ⟨P,p,Nat.le_trans t (by simpa using Nat.pow_le_pow_right hk (show 1≤r.succ+1 by omega)),g⟩

theorem patch_grid (sa : Tiny A q) (sb : Tiny B q) (hk : 0<K)
    (la : mass A≤(r+1)*q) (lb : mass B≤(r+1)*q)
    (pay : ∀ C D, C⊆A → D⊆B → mass C+mass D≤4*q → Fee f C D K) :
    Fee f A B (K^((r+1)*(r+1))) := by
  rw [Nat.pow_mul]
  apply chunks sa (Nat.pow_pos hk) la
  intro C c lo
  have w : Fee (fun v u => f u v) B C (K^(r+1)) := by
    apply chunks sb hk lb
    intro D d hi
    exact (pay C D c d (by omega)).flip
  exact w.flip

end ILR.Joint.Bridge
