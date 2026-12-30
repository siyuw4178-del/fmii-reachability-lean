import ILR.Bounds.PrevisitBoost
namespace ILR.Joint.Previsit
open Free Spectrum
open Bridge (lcmList list_spec list_pos Fee Tiny absolute present square cube cubeRoot cube_spec
  heavy_light big_cost reduce_row absolute_bound overhead_power)
variable {a b c d i j k l n m x y r s t p q z h Y K : Nat} {A B C D : Row} {L S : List Nat}
  {u v : Nat × Nat}


namespace Fast


def Stock (S : List Nat) (z : Nat) := S.Nodup ∧ ∀ p∈S,Prime p ∧ 4*z<p
def merge (S L : List Nat) := S ++ L.filter fun p => decide (p∉S)
theorem merged : p∈merge S L ↔ p∈S ∨ p∈L := by
  simp only [merge,List.mem_append,List.mem_filter,decide_eq_true_eq]
  by_cases b : p∈S <;> simp [b]

theorem together (l : Stock S z) (h : L.Nodup) (g : ∀ p∈L,Prime p) :
    Independent (merge S L) := by
  have pr (p : Nat) (e : p∈merge S L) : Prime p :=
    (merged.mp e).elim (fun i => (l.2 _ i).1) (g p)
  have nd : (merge S L).Nodup := List.pairwise_append.mpr
    ⟨l.1,filtered _ h,fun a i b j e => of_decide_eq_true (List.mem_filter.mp j).2 (e ▸ i)⟩
  apply indep_list nd (fun p e => (pr p e).1)
  intro a i b j p pp u v
  have f := ((pr _ i).2 _ u).resolve_left (by have := pp.1;omega)
  have g := ((pr _ j).2 _ v).resolve_left (by have := pp.1;omega)
  exact f.symm.trans g

theorem saturate (pr : Prime p) (h : a+b≤z) (k : c+d≤z) (l : z<p)
    (g : 0<det a b c d) (e : (p:Int)∣det a b c d) : 0<b ∧ 0<c := by
  have q : ¬(p:Int)∣(↑a:Int)*d := by
    have : 0<(↑a:Int)*d := by
      have : 0≤(↑b:Int)*c := Int.mul_nonneg (by omega) (by omega)
      unfold det at g;omega
    have a0 : 0<a := by by_cases h : a=0; simp [h] at this;omega
    have d0 : 0<d := by by_cases h : d=0; simp [h] at this;omega
    rw [←Int.natCast_mul,Int.ofNat_dvd]
    intro u
    have s := strip pr (show ¬p∣a from fun e => by have := Nat.le_of_dvd a0 e;omega) u
    have := Nat.le_of_dvd d0 s;omega
  by_cases u : b=0
  · exact False.elim (q (by simpa [det,u] using e))
  by_cases v : c=0
  · exact False.elim (q (by simpa [det,v] using e))
  omega

def Assigned (A B : Row) (S : List Nat) (x y p : Nat) (u v : Nat × Nat) :=
  Pick (boost S A) (base B) x y p u v ∧
  (p∈S → u=(p,1) ∧ v=(0,1)) ∧ (p∉S → u∈A ∧ v∈B)

theorem ordinary (xp : z<p) (e : p∉S) (st : Stock S z) (ta : Tiny A z) (tb : Tiny B z)
    (work : Works A B x y p) : ∃ u v, Assigned A B S x y p u v := by
  obtain ⟨u,v,a,b,f,hi⟩ := work
  have g := saturate f.pr (ta _ a) (tb _ b) xp f.freq f.period
  refine ⟨u,v,⟨boosted.mpr (.inr a),based.mpr (.inr ⟨b,g.2⟩),f,?_⟩,
    fun i => False.elim (e i),fun _ => ⟨a,b⟩⟩
  intro w h t
  rcases boosted.mp h with ⟨q,j,rfl⟩|i
  · have k := fast_pos (show u.1<q by have := ta _ a;have := (st.2 _ j).2;omega) g.1
    rw [wedge,flip_det] at t;dsimp at t;omega
  exact hi w i t

theorem synthetic (h : p∈S) (st : Stock S z) (ta : Tiny A z) (s : Side x y A B)
    (hx : 0<x) (hy : 0<y) (lim : x≤4*z) :
    ∃ u v, Assigned A B S x y p u v := by
  obtain ⟨pr,l⟩ := st.2 _ h
  have g : Tag p 1 0 1 x y p := by
    refine ⟨fast_pos (by omega) hy,?_,?_,pr,pr.1,?_,?_⟩
    · rw [det01];omega
    · rw [det01];omega
    · rw [det01];exact Int.dvd_refl _
    rw [det01,Int.ofNat_dvd]
    exact fun u => Nat.not_le_of_lt (by omega) (Nat.le_of_dvd hx u)
  refine ⟨(p,1),(0,1),⟨boosted.mpr (.inl ⟨p,h,rfl⟩),based.mpr (.inl rfl),g,?_⟩,
    fun _ => ⟨rfl,rfl⟩,fun f => False.elim (f h)⟩
  intro w e t
  rw [wedge,det01,Int.ofNat_dvd]
  intro d
  rcases boosted.mp e with ⟨q,j,rfl⟩|i
  · have f : p=q := ((st.2 _ j).1.2 _ d).resolve_left (by have :=pr.1;omega)
    simp [wedge,det,f] at t
  have := Nat.le_of_dvd (redPos (s.1 _ i)) d
  have := ta _ i;omega

theorem cover (st : Stock S z) (lim : x≤4*z) (hx : 0<x) (hy : 0<y)
    (tall : (mass A+mass B)*(mass A+mass B)*(mass A+mass B) ≤ volume S)
    {U V : Nat → Nat × Nat}
    (chosen : ∀ p∈merge S L, Assigned A B S x y p (U p) (V p)) :
    Universal (merge S L) U V x y := by
  intro t t0 miss
  by_cases ok : ∀ p∈S,p∣t
  · have large := Nat.le_trans tall (Nat.le_of_dvd t0 (all_divide st.1 (fun p h => (st.2 _ h).1) ok))
    obtain ⟨p,h,f⟩ : ∃ p∈merge S L, ¬p∣t :=
      Classical.byContradiction (fun w => miss ((list_spec _ _).mpr
        fun p h => Classical.byContradiction (fun l => w ⟨p,h,l⟩)))
    have a := chosen _ h
    obtain ⟨u,v⟩ := a.2.2 (fun e => f (ok p e))
    have i := Tail.fits (a:=(U p).1) (b:=(U p).2) u
    have j := Tail.fits (a:=(V p).1) (b:=(V p).2) v
    exact ⟨p,h,a.1.2.2.1.complete f (by omega) large⟩
  obtain ⟨p,h,f⟩ : ∃ p∈S, ¬p∣t := Classical.byContradiction (fun w =>
    ok (fun p h => Classical.byContradiction (fun l => w ⟨p,h,l⟩)))
  have mem : p∈merge S L := merged.mpr (.inl h)
  obtain ⟨a,b⟩ := (chosen p mem).2.1 h
  refine ⟨p,mem,?_⟩
  rw [a,b]
  exact fast t0 hx hy (by have := (st.2 _ h).2;omega) (st.2 _ h).1 f

end Fast
end ILR.Joint.Previsit
