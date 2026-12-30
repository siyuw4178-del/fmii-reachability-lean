import ILR.Bounds.ScaleLoss

namespace ILR.Joint.Spectrum
open Free Bridge
variable {a b c d i j k l n m x y r s t p q Y : Nat} {A B : Row} {L : List Nat}

/-- The elementary natural-prime predicate. -/
def Prime (p : Nat) := 1<p ∧ ∀ k, k∣p → k=1 ∨ k=p

theorem factor (h : 1<n) : ∃ p, Prime p ∧ p∣n := by
  obtain ⟨p,⟨l,u⟩,g⟩ := least_exists (F:=fun m => 1<m ∧ m∣n) n ⟨h,Nat.dvd_refl _⟩
  refine ⟨p,⟨l,?_⟩,u⟩
  intro m e
  have b := Nat.le_of_dvd (by omega) e
  have := Nat.pos_of_dvd_of_pos e (by omega)
  by_cases q : m=1
  · exact .inl q
  exact .inr (Nat.le_antisymm b (g m ⟨by omega,Nat.dvd_trans e u⟩))

theorem strip (h : Prime p) (g : ¬p∣a) (u : p∣a*b) : p∣b := by
  have e : Nat.gcd p a = 1 := by
    rcases h.2 _ (Nat.gcd_dvd_left p a) with t|t
    · exact t
    have := Nat.gcd_dvd_right p a
    rw [t] at this;contradiction
  have hd := Nat.dvd_gcd (Nat.dvd_mul_right p b) u
  rwa [Nat.gcd_mul_right,e,Nat.one_mul] at hd

def volume : List Nat → Nat
 | [] => 1
 | a::L => a*volume L

theorem element_divides (h : p∈L) : p∣volume L := by
  induction L with
  | nil => contradiction
  | cons a L ih =>
    rw [volume]
    rcases List.mem_cons.mp h with rfl|e
    · exact Nat.dvd_mul_right _ _
    exact Nat.dvd_trans (ih e) (Nat.dvd_mul_left _ _)

theorem avoided (f : Prime p) (g : p∉L) (h : ∀ q∈L, Prime q) : ¬p∣volume L := by
  induction L with
  | nil =>
    intro e
    have := Nat.eq_one_of_dvd_one e
    have := f.1;omega
  | cons a L ih =>
    simp only [List.mem_cons,not_or] at g
    have t : ¬p∣a := by
      intro e
      rcases (h _ List.mem_cons_self).2 p e with w|w
      · have := f.1;omega
      exact g.1 w
    exact fun u => ih g.2 (fun _ m => h _ (List.mem_cons_of_mem _ m)) (strip f t u)

theorem all_divide (nd : L.Nodup) (h : ∀ p∈L, Prime p) (z : ∀ p∈L, p∣n) :
    volume L∣n := by
  induction L with
  | nil => exact Nat.one_dvd _
  | cons a L ih =>
    obtain ⟨f,t⟩ := List.nodup_cons.mp nd
    have pa := h _ List.mem_cons_self
    have rest := fun p (g : p∈L) => h _ (List.mem_cons_of_mem _ g)
    obtain ⟨k,e⟩ := ih t rest (fun _ g => z _ (List.mem_cons_of_mem _ g))
    have u := z _ List.mem_cons_self
    rw [e] at u ⊢
    rw [volume,Nat.mul_comm a]
    exact Nat.mul_dvd_mul_left _ (strip pa (avoided pa f rest) u)

theorem sizes (h : ∀ p∈L, a≤p ∧ p≤b) :
    a^L.length ≤ volume L ∧ volume L ≤ b^L.length := by
  induction L with
  | nil => simp [volume]
  | cons a' L ih =>
    obtain ⟨l,w⟩ := ih (fun _ g => h _ (List.mem_cons_of_mem _ g))
    obtain ⟨lo,hi⟩ := h _ List.mem_cons_self
    rw [List.length_cons,Nat.pow_succ,Nat.pow_succ,volume,Nat.mul_comm a']
    exact ⟨Nat.mul_le_mul l lo,Nat.mul_le_mul w hi⟩

/-- A smooth d≤n² divides L(n)^3; no distribution theorem on primes needed.
    Multiply the next prime p into the first bin if possible. If p*a>n then
    b*c≤n, so merge the other two bins and give p its own bin. -/
theorem regroup (hn : 0<n) (hd : 0<d) (sq : d≤n*n)
    (h : ∀ p, Prime p → p∣d → p≤n) :
    ∃ a b c, 0<a ∧ 0<b ∧ 0<c ∧ a≤n ∧ b≤n ∧ c≤n ∧ d=a*(b*c) := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases z : d=1
    · exact ⟨1,1,1,by decide,by decide,by decide,hn,hn,hn,z⟩
    obtain ⟨p,pr,e⟩ := factor (show 1<d by omega)
    have l := h _ pr e
    obtain ⟨k,u⟩ := e
    have g : 0<k := by
      by_cases v : k=0
      · simp [v] at u;omega
      omega
    have p1 := pr.1
    have lt : k<d := by
      have := Nat.mul_lt_mul_of_pos_right p1 g
      rw [Nat.one_mul] at this;omega
    obtain ⟨a,b,c,pa,pb,pc,sa,sb,sc,rfl⟩ := ih k lt g (by omega)
      (fun _ v f => h _ v (Nat.dvd_trans f (by rw [u];exact Nat.dvd_mul_left _ _)))
    rw [← Nat.mul_assoc] at u
    by_cases sz : p*a≤n
    · exact ⟨p*a,b,c,Nat.mul_pos (by omega) pa,pb,pc,sz,sb,sc,u⟩
    have v := Nat.le_trans (Nat.mul_le_mul_right (b*c) (show n≤p*a by omega))
      (show p*a*(b*c)≤n*n by omega)
    exact ⟨p,a,b*c,by omega,pa,Nat.mul_pos pb pc,l,sa,Nat.le_of_mul_le_mul_left v hn,
      by rw [u,Nat.mul_assoc]⟩

end ILR.Joint.Spectrum
