import ILR.Bounds.PrevisitFastTags
namespace ILR.Joint.Previsit
open Free Spectrum
open Bridge (lcmList list_spec list_pos Fee Tiny absolute present square cube cubeRoot cube_spec
  heavy_light big_cost reduce_row absolute_bound overhead_power)
variable {a b c d i j k l n m x y r s t p q z h Y K : Nat} {A B C D : Row} {L S : List Nat}
  {u v : Nat × Nat}


namespace Fast

def rent (z : Nat) := (2^31)*z

theorem output (top : Cap n K) (ca : Clean A) (cb : Clean B)
    (ta : Tiny A z) (tb : Tiny B z)
    (h : ∀ v∈B,v.1<v.2) (g : Side x y A B) (fst : ∃ a b, (a,b)∈A)
    (hx : 0<x) (hy : 2≤y) (width : x+y≤4*z)
    (hj : n<cube (j+1)) (wide : square j≤z)
    (hz : 5≤z) (nz : n≤z*z)
    (space : mass A+mass B+rent z≤n)
    (nod : L.Nodup) (works : ∀ p∈L,z<p ∧ Prime p ∧ Works A B x y p) :
    lcmList L≤K := by
  obtain ⟨S,nd,len,weight,mem⟩ := stock 6 (4*z) (by omega)
  have st : Stock S z := ⟨nd,fun p w => ⟨(mem _ w).1,(mem _ w).2.1⟩⟩
  have xq (q : Nat) (w : q∈S) : x<q := by have := (mem _ w).2.1;omega
  have zq (q : Nat) (w : q∈S) : z<q := by have := (mem _ w).2.1;omega
  have cg := stretch g hx (by omega) xq
  have ac := boost_clean g ta ca nd zq
  have bc := base_clean cb
  have tuples : ∀ p, ∃ w : (Nat × Nat) × (Nat × Nat),
      p∈merge S L → Assigned A B S x y p w.1 w.2 := by
    intro p
    by_cases m : p∈S
    · obtain ⟨a,b,f⟩ := synthetic m st ta g hx (by omega) (by omega)
      exact ⟨(a,b),fun _ => f⟩
    by_cases e : p∈L
    · obtain ⟨a,b,f⟩ := ordinary (works p e).1 m st ta tb (works p e).2.2
      exact ⟨(a,b),fun _ => f⟩
    exact ⟨((0,0),(0,0)),fun f => False.elim ((merged.mp f).elim m e)⟩
  let pair := fun p => Classical.choose (tuples p)
  have chosen : ∀ p∈merge S L, Assigned A B S x y p (pair p).1 (pair p).2 :=
    fun p => Classical.choose_spec (tuples p)
  have ok := together st nod fun p w => (works p w).2.1
  have tall : (mass A+mass B)*(mass A+mass B)*(mass A+mass B) ≤ volume S := by
    have a : mass A+mass B≤z*z := by omega
    apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul a a) a)
    have et : z*z*(z*z)*(z*z)=z^6 := by rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_succ,
        Nat.pow_succ,Nat.pow_succ,Nat.pow_one];simp [Nat.mul_assoc]
    rw [et]
    exact Nat.le_trans (Nat.pow_le_pow_left (by omega : z≤4*z) 6) weight
  have sched := cover st (by omega) hx (by omega) tall
    (U:=fun p => (pair p).1) (V:=fun p => (pair p).2) chosen
  let bill := mass (boost S A)+mass (base B)+3+(x+y)
  have h₁ := count cb.1 (show mass B≤n by omega) hj
  have h₂ : 2*(base B).length+z+8+bill≤n := by
    have c := base_cost B
    have a := boost_cost (A:=A) (S:=S) (z:=20^6*(4*z)) fun p w => (mem _ w).2.2
    rw [len] at a
    unfold bill
    unfold rent at space
    omega
  have bounds (v) (i : v∈base B) : v.1<v.2 ∧ v.1+v.2≤z := by
    rcases based.mp i with rfl|e
    · exact ⟨by decide,by dsimp;omega⟩
    exact ⟨h _ e.1,tb _ e.1⟩
  obtain ⟨a,b,f⟩ := fst
  let F : Rig := ⟨boost S A,base B,x,y,hx,hy,cg,⟨a,b,boosted.mpr (.inr f)⟩,
    ac.2,merge S L,[],by simp,ok,
    (fun p => (pair p).1),(fun p => (pair p).2),
    fun p e => ⟨(chosen _ e).1.1,(chosen _ e).1.2.1,(chosen _ e).1.2.2.1⟩,
    fun p e => (chosen _ e).1.2.2.2,Or.inr sched,addr (base B),z,n-bill,
    fun v w => ⟨(bounds _ w).1,(bounds _ w).2,Nat.succ_pos _,at_most w bc.1⟩,
    fun _ e _ f => addr_order e f bc,fun _ e _ f => addr_unique e f bc,by omega⟩
  have eq : F.size=n := by
    change mass (boost S A)+mass (base B)+(n-bill)+3+(1+0)*(x+y)=n
    unfold bill at *;omega
  have d : lcmList L ∣ F.P := (list_spec _ _).mpr (fun p e =>
    (list_spec (merge S L) _).mp (Nat.dvd_refl _) p (merged.mpr (.inr e)))
  exact Nat.le_trans (Nat.le_of_dvd F.Ppos d) (top F ac.1 bc.1 eq)

end Fast
end ILR.Joint.Previsit
