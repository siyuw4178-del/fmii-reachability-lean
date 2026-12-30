import ILR.Bounds.Labels

namespace ILR.Joint.Volume
open Free Spectrum
variable {a b c d i j k l n m x y r s t p q Y : Nat} {A B : Row} {L S : List Nat}

def coord (f : Nat × Nat → Nat) (A : Row) := (A.map f).sum
abbrev X := coord Prod.fst
abbrev Yc := coord Prod.snd

theorem add_rows (A : Row) : X A + Yc A = mass A := by
  induction A with
  | nil => simp [X,Yc,coord,mass]
  | cons a A ih =>
    simp only [X,Yc,coord,mass,List.map_cons,List.sum_cons] at *
    omega

theorem row_sum (h : ∀ v∈B, 0<det a b v.1 v.2) :
    (differences a b B).sum+b*X B=a*Yc B := by
  induction B with
  | nil => simp [X,Yc,coord,differences]
  | cons u B ih =>
    have g := h _ List.mem_cons_self
    have e := ih (fun _ m => h _ (List.mem_cons_of_mem _ m))
    simp only [X,Yc,coord,differences,List.map_cons,List.sum_cons,Nat.mul_add,det,
      ←Int.ofNat_mul] at *
    omega

theorem join_sum (L S : List Nat) : (L++S).sum = L.sum+S.sum := by
  induction L with
  | nil => simp
  | cons t L ih => simp [ih,Nat.add_assoc]

theorem det_sum (s : Side x y A B) :
    (allDets A B).length = A.length*B.length ∧
    (allDets A B).sum + Yc A * X B = X A * Yc B := by
  induction A with
  | nil => simp [allDets,Yc,X,coord]
  | cons u A ih =>
    obtain ⟨l,e⟩ := ih ⟨fun _ h => s.1 _ (List.mem_cons_of_mem _ h),s.2⟩
    have h := s.1 _ List.mem_cons_self
    have g := row_sum (a:=u.1) (b:=u.2) (B:=B) (fun _ f =>
      cut_increasing (strict_length h).1 (strict_length (s.2 _ f)).2 h (s.2 _ f))
    change (differences u.1 u.2 B ++ allDets A B).length=_ ∧
      (differences u.1 u.2 B ++ allDets A B).sum+_=_
    rw [List.length_append,join_sum]
    simp only [Yc,X,coord,differences,Nat.add_mul,List.map_cons,List.sum_cons,List.length_cons,
      List.length_map,Nat.succ_mul] at *
    omega

theorem coord_le (f : Nat × Nat → Nat) (h : ∀ u∈A, 0<f u) : A.length≤coord f A := by
  induction A with
  | nil => simp
  | cons t A ih =>
    have := ih (fun _ e => h _ (List.mem_cons_of_mem _ e))
    have := h _ List.mem_cons_self
    simp only [coord,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

theorem mass_filter (f : Nat × Nat → Bool) (A : Row) :
    mass (A.filter f) ≤ mass A := by
  induction A with
  | nil => simp
  | cons u A ih =>
    rw [List.filter_cons]
    split
    · simpa [mass] using ih
    exact Nat.le_trans ih (by simp [mass])

structure Clean (n Y : Nat) (A B : Row) (L : List Nat) : Prop where
  cut : ∃ x y, Side x y A B
  budget : mass A+mass B ≤ n
  left : ∀ u∈A, 0<u.2
  right : ∀ v∈B, 0<v.1
  distinct : L.Nodup
  contain : ∀ p∈L, Hit n Y (allDets A B) p

theorem clean_at (h : r≤count n Y) :
    ∃ A B L, Clean n Y A B L ∧ L.length = r := by
  obtain ⟨x,y,A,B,sz,s,e⟩ := count_attained n Y
  let f := fun u : Nat × Nat => decide (0<u.2)
  let g := fun v : Nat × Nat => decide (0<v.1)
  let U := A.filter f
  let V := B.filter g
  let T := hits n Y (allDets A B)
  have w : T.length = count n Y := e
  have nd : T.Nodup := filtered _ List.nodup_range
  refine ⟨U,V,T.take r,⟨⟨x,y,?_,?_⟩,?_,?_,?_,(List.take_sublist r _).nodup nd,?_⟩,?_⟩
  · exact fun _ u => s.1 _ (List.mem_filter.mp u).1
  · exact fun _ u => s.2 _ (List.mem_filter.mp u).1
  · exact Nat.le_trans (Nat.add_le_add (mass_filter f A) (mass_filter g B)) sz
  · exact fun _ u => of_decide_eq_true (List.mem_filter.mp u).2
  · exact fun _ u => of_decide_eq_true (List.mem_filter.mp u).2
  · intro p z
    have k : p∈hits n Y (allDets A B) := List.mem_of_mem_take z
    obtain ⟨u,l,v,j,hl,hj,r,u'⟩ := pair_positive k sz s
    obtain ⟨a,b,_⟩ := (valid_hit k).1
    exact ⟨a,b,_,List.mem_flatMap.mpr ⟨u,List.mem_filter.mpr ⟨l,decide_eq_true hl⟩,
      List.mem_map.mpr ⟨v,List.mem_filter.mpr ⟨j,decide_eq_true hj⟩,rfl⟩⟩,r,u'⟩
  rw [List.length_take,w,Nat.min_eq_left h]

end ILR.Joint.Volume
