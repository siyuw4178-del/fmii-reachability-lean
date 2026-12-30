import ILR.Bounds.Patches

/-! Eliminate repeated periods modulo the determinant. This part does
    not depend on the graph or on any assignment of edges to SCCs. -/
namespace ILR.Joint
variable {a b c d r s x y i j k l n D P B T : Nat}
         {S V : Nat → Nat → Prop}

inductive Combo (S : Nat → Nat → Prop) : Nat → Nat → Prop where
  | zero : Combo S 0 0
  | step {i j a b} : Combo S i j → S a b → Combo S (i+a) (j+b)

theorem Combo.add (g : Combo S x y) (h : Combo S i j) : Combo S (x+i) (y+j) := by
  induction h with
  | zero => exact g
  | step _ h ih => rw [← Nat.add_assoc,← Nat.add_assoc]; exact ih.step h

theorem Combo.mul (h : S a b) (k : Nat) : Combo S (a*k) (b*k) := by
  induction k with
  | zero => simp; exact .zero
  | succ k ih => rw [Nat.mul_succ,Nat.mul_succ]; exact ih.step h

theorem Combo.mono (h : Combo S x y) (w : ∀ p q, S p q → V p q) : Combo V x y := by
  induction h with
  | zero => exact .zero
  | step _ h ih => exact ih.step (w _ _ h)

theorem Combo.strip (h : Combo S x y) (a b : Nat) :
    ∃ i j k, Combo (fun u v => S u v ∧ (u,v) ≠ (a,b)) i j ∧ x=i+a*k ∧ y=j+b*k := by
  induction h with
  | zero => exact ⟨0,0,0,.zero,by simp,by simp⟩
  | @step i j u v _ e ih =>
    obtain ⟨r,s,k,c,rfl,rfl⟩ := ih
    by_cases eq : (u,v)=(a,b)
    · cases eq
      exact ⟨r,s,k+1,c,by rw [Nat.mul_succ]; omega,by rw [Nat.mul_succ]; omega⟩
    · exact ⟨_,_,k,c.step ⟨e,eq⟩,by omega,by omega⟩

def cart (L : List Nat) (n : Nat) :=
  L.flatMap (fun a => (List.range (n+1)).map (fun b => (a,b)))

theorem length_cart (L : List Nat) (n : Nat) : (cart L n).length = L.length*(n+1) := by
  induction L with
  | nil => simp [cart]
  | cons a L ih =>
    simp only [cart,List.flatMap_cons,List.length_append,List.length_map,List.length_range,
      List.length_cons,Nat.succ_mul] at *
    omega

def box (n : Nat) := cart (List.range (n+1)) n

theorem mem_box (h : a+b≤n) : (a,b) ∈ box n :=
  List.mem_flatMap.mpr ⟨a,List.mem_range.mpr (by omega),
    List.mem_map.mpr ⟨b,List.mem_range.mpr (by omega),rfl⟩⟩

theorem split_count {p : Nat} (_h : 0<T) (e : p*T = a*k+c*l) (u : Nat) :
    p*u = p*(u%T) + a*(k*(u/T)) + c*(l*(u/T)) := by
  calc
    _ = p*(u%T + T*(u/T)) := by rw [Nat.mod_add_div]
    _ = _ := by rw [Nat.mul_add,← Nat.mul_assoc p T,e,Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc]; omega

def Frame (S : Nat → Nat → Prop) (T a b c d : Nat) :=
  ∀ p q, S p q → ∃ k l, p*T=a*k+c*l ∧ q*T=b*k+d*l

theorem bounded_rest (L : List (Nat×Nat)) (ht : 0<T) (f : Frame S T a b c d)
    (small : ∀ p q, S p q → p+q≤n) (box' : ∀ p q, S p q → (p,q) ∈ L)
    (g : Combo S x y) :
    ∃ i j k l, Combo S i j ∧ i+j ≤ L.length*(n*T) ∧
      x=i+a*k+c*l ∧ y=j+b*k+d*l := by
  induction L generalizing S x y with
  | nil =>
    cases g with
    | zero => exact ⟨0,0,0,0,.zero,by simp,by simp,by simp⟩
    | step _ h => have e := box' _ _ h; simp at e
  | cons w L ih =>
    obtain ⟨p,q⟩ := w
    rw [List.length_cons,Nat.succ_mul]
    let V := fun u v => S u v ∧ (u,v) ≠ (p,q)
    have sub : ∀ u v, V u v → S u v := fun _ _ h => h.1
    obtain ⟨x',y',t,g',rfl,rfl⟩ := g.strip p q
    obtain ⟨i,j,k,l,r,hl,ex,ey⟩ :=
      ih (S:=V) (fun u v h => f u v h.1) (fun u v h => small u v h.1)
        (fun u v h => (List.mem_cons.mp (box' _ _ h.1)).resolve_left h.2) g'
    by_cases e : S p q
    · obtain ⟨a',b',ha,hb⟩ := f p q e
      have len := Nat.mul_le_mul (small p q e) (Nat.le_of_lt (Nat.mod_lt t ht))
      rw [Nat.add_mul] at len
      refine ⟨_,_,k+a'*(t/T),l+b'*(t/T),(r.mono sub).add (.mul e (t%T)),by omega,?_,?_⟩
      · rw [split_count ht ha t,Nat.mul_add a,Nat.mul_add c]
        omega
      · rw [split_count ht hb t,Nat.mul_add b,Nat.mul_add d]
        omega
    · have inL : ∀ u v, S u v → (u,v) ∈ L := by
        intro u v h
        rcases List.mem_cons.mp (box' _ _ h) with he | he
        · cases he; contradiction
        exact he
      obtain ⟨u,v,k,l,z,h1,h2,h3⟩ := ih f small inL g
      exact ⟨u,v,k,l,z,by omega,h2,h3⟩

end ILR.Joint
