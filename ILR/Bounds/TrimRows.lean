import ILR.Bounds.ScaleLoss

namespace ILR.Joint.Trim
open Free Bridge
variable {a b c d i j k l n m x y r s t p q Y K : Nat} {A B C D E : Row}
  {f : Nat × Nat → Nat × Nat → Nat}

/-- Pack from the left. The first over-budget endpoint is charged separately. -/
theorem split (g : q < mass A) :
    ∃ C u D, A = C ++ u::D ∧ mass C≤q ∧ q+1+mass D≤mass A := by
  induction A generalizing q with
  | nil => simp [mass] at g
  | cons a A ih =>
    have m : mass (a::A)=a.1+a.2+mass A := by simp [mass]
    by_cases z : q<a.1+a.2
    · exact ⟨[],a,A,rfl,by simp [mass],by omega⟩
    obtain ⟨C,u,D,e,p,g⟩ := ih (q:=q-(a.1+a.2)) (by omega)
    have l : mass (a::C)=a.1+a.2+mass C := by simp [mass]
    exact ⟨a::C,u,D,by simp [e],by omega,by omega⟩

/-- A predicate encoding the ability to pay for all rows by ≤r blocks of
    budget q. Fee only asks for a common multiple of the labels. -/
def Patches (A : Row) (r q : Nat) : Prop :=
  ∀ {f : Nat × Nat → Nat × Nat → Nat} {B : Row} {K : Nat}, 0<K →
    (∀ C, C⊆A → mass C≤q → Fee f C B K) → Fee f A B (K^r)

theorem patch_one (x : mass A≤q) (l : 0<r) : Patches A r q := by
  intro f B K h g
  obtain ⟨w,p,b,y⟩ := g _ (fun _ e => e) x
  exact ⟨w,p,Nat.le_trans b (by simpa using Nat.pow_le_pow_right h (show 1≤r by omega)),y⟩

theorem patch_more (x : mass A≤q) (g : Patches C r q) : Patches (A++C) (r+1) q := by
  intro f B K h p
  have e := p A (fun _ z => List.mem_append_left _ z) x
  have l := g h (fun D d => p D (fun _ z => List.mem_append_right _ (d z)))
  rw [Nat.pow_succ,Nat.mul_comm]
  exact e.join l (fun _ u => u)

theorem strip_row (z : mass A < (r+1)*(q+1)) :
    ∃ C E, C⊆A ∧ E⊆A ∧ A⊆C++E ∧ Patches C (r+1) q ∧ E.length≤r := by
  induction r generalizing A with
  | zero =>
    rw [Nat.zero_add,Nat.one_mul] at z
    exact ⟨A,[],fun _ h => h,by simp,by simp,patch_one (by omega) (by omega),by simp⟩
  | succ r ih =>
    by_cases b : mass A≤q
    · exact ⟨A,[],fun _ h => h,by simp,by simp,patch_one b (by omega),by simp⟩
    obtain ⟨T,u,D,e,p,f⟩ := split (Nat.lt_of_not_ge b)
    rw [Nat.succ_mul] at z
    obtain ⟨C,E,g,w,m,t,l⟩ := ih (A:=D) (by omega)
    subst A
    refine ⟨T++C,u::E,?_,?_,?_,patch_more p t,by simp [l]⟩
    · intro a h
      rcases List.mem_append.mp h with v|v
      · exact List.mem_append_left _ v
      exact List.mem_append_right _ (List.mem_cons_of_mem _ (g v))
    · intro a h
      exact List.mem_append_right _ (List.cons_subset_cons _ w h)
    intro a h
    rcases List.mem_append.mp h with v|v
    · exact List.mem_append_left _ (List.mem_append_left _ v)
    rcases List.mem_cons.mp v with rfl|i
    · exact List.mem_append_right _ List.mem_cons_self
    rcases List.mem_append.mp (m i) with j|j
    · exact List.mem_append_left _ (List.mem_append_right _ j)
    exact List.mem_append_right _ (List.mem_cons_of_mem _ j)

theorem grid (a : Patches A r p) (b : Patches B s q) (hk : 0<K)
    (pay : ∀ C D, C⊆A → D⊆B → mass C+mass D≤p+q → Fee f C D K) :
    Fee f A B (K^(r*s)) := by
  rw [Nat.mul_comm r s,Nat.pow_mul]
  apply a (Nat.pow_pos hk)
  intro C c lo
  have w : Fee (fun v u => f u v) B C (K^s) := by
    apply b hk
    intro D d hi
    exact (pay C D c d (by omega)).flip
  exact w.flip

end ILR.Joint.Trim
