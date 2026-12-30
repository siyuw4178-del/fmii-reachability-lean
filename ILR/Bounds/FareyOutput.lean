import ILR.Bounds.FareyAssign
namespace ILR.Joint.Previsit.Reset
open Free Spectrum
open Bridge (Slot red blue shade_len mstep lcmList list_spec list_pos slots slots_len
  front front_zero front_bound aligned_prefix residual color_step front_step)
open Direct (addR addL scaleR scaleL)
variable {a b c d i j k l n m x y r s t p q z h Y : Nat} {A B : Row} {L : List Nat}

variable {S P : List Nat} {u v : Nat × Nat} {K : Nat}


theorem volumePower (g : ∀p∈S, Y≤p) : Y^S.length≤volume S := by
  induction S with
  | nil => simp [volume]
  | cons p S ih =>
    rw [List.length_cons,Nat.pow_succ,Nat.mul_comm,volume]
    exact Nat.mul_le_mul (g _ List.mem_cons_self) (ih (fun _ e => g _ (List.mem_cons_of_mem _ e)))

theorem stocks (s : SafeStock A B S x Y) (nz : n≤Y*Y) :
    n*n*n≤volume S := by
  have h := volumePower (S:=S) (Y:=Y) (fun p u => by have := (s.stock.2 _ u).2;omega)
  rw [s.six] at h
  apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul nz nz) nz)
  rw [show Y*Y*(Y*Y)*(Y*Y)=Y^6 by rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_succ,
        Nat.pow_succ,Nat.pow_succ,Nat.pow_one];simp [Nat.mul_assoc]]
  exact h

def Cap (n K : Nat) := ∀ G : Plan, G.size=n → lcmList G.ordinary ≤ K*period G.Y

theorem output (top : Cap n K) (g : ReadyRows A B x y Y) (s : SafeStock A B S x Y)
    (nz : n≤Y*Y) (space : mass A+mass B+(x+y)+500*Y≤n)
    (nd : P.Nodup) (tags : ∀p∈P, Useful A B S x y Y p) :
    lcmList P≤K*period Y := by
  have tuples : ∀p, ∃z : (Nat×Nat)×(Nat×Nat)×Nat, p∈Fast.merge S P →
      Put A B S P x y Y p z.1 z.2.1 z.2.2 := by
    intro p
    by_cases h : p∈Fast.merge S P
    · obtain ⟨u,v,m,t⟩ := assign g s tags h
      exact ⟨(u,v,m),fun _ => t⟩
    exact ⟨((0,0),(0,0),0),fun v => False.elim (h v)⟩
  let z := fun p => Classical.choose (tuples p)
  have chosen : ∀p∈Fast.merge S P, Put A B S P x y Y p (z p).1 (z p).2.1 (z p).2.2 :=
    fun p => Classical.choose_spec (tuples p)
  have stock : S≠[] := by intro e;have := s.six;rw [e] at this;contradiction
  obtain ⟨q,f⟩ := List.exists_mem_of_ne_nil _ stock
  have life : (q,1)≠(x,y) := by
    have e := (readyQuick g s f).2
    intro k;cases k;simp [det] at e
  let bill := mass (deck A S x y)+mass (Fast.base B)
  have hY := g.size
  have fit : bill+8*Y≤n := by
    have q := Fast.boost_cost (A:=A) s.size
    rw [s.six] at q
    have u := (Fast.base_cost B).1
    rw [show bill=(x+y)+mass (Fast.boost S A)+mass (Fast.base B) by simp [bill,deck,mass]]
    omega
  have active (v) (i : v∈Fast.base B) : 8*(v.1+v.2)≤(n-bill)*v.2 := by
    have h := Nat.mul_le_mul_left 8 (readyBlue g i).2.1
    rw [←Nat.mul_assoc] at h
    exact Nat.le_trans h (Nat.mul_le_mul_right _ (by omega))
  have sep : ∀u∈deck A S x y, ∀v∈Fast.base B, 0<wedge u v := by
    intro w j v k
    have e := (readyBlue g k).2.2
    obtain ⟨l,rfl|u⟩ := readyRed g s j
    · exact e
    exact cut_increasing l (strict_length e).2 u e
  let F : Plan := ⟨deck A S x y,Fast.base B,x,y,Y,g.red,List.mem_cons_self,
    ⟨_,_,presentA.mpr (.inr (.inl ⟨_,f,rfl⟩)),life⟩,sep,deckClean g s,Fast.base_clean g.cb,
    fun _ e => (readyRed g s e).1,fun _ e => (readyBlue g e).1,n-bill,by omega,active,
    P,S,s.stock,nd,fun _ e => (tags _ e).outside,
    fun p => (z p).1,fun p => (z p).2.1,fun p => (z p).2.2,
    fun _ h => (chosen _ h).origins,
    fun _ h => (chosen _ (Fast.merged.mpr (.inr h))).normal h,
    fun _ h => (chosen _ (Fast.merged.mpr (.inl h))).clock h,
    stocks s (show bill≤Y*Y by omega),fun _ e => (chosen _ e).chooseA,fun _ e => (chosen _ e).chooseB⟩
  exact top F (show bill+(n-bill)=n by omega)

end ILR.Joint.Previsit.Reset
