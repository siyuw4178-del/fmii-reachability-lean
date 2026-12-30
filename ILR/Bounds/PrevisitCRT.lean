import ILR.Bounds.PrevisitTransfer

namespace ILR.Joint.Previsit
open Free Spectrum
open Bridge (Slot red blue shade_len mstep lcmList list_spec list_pos slots slots_len
  front front_zero front_bound aligned_prefix residual color_step front_step)
open Direct (addR addL scaleR scaleL)
variable {a b c d i j k l n m x y r s t p q z h : Nat} {A B : Row} {L : List Nat}

/-- Pairwise coprimality as successive gcd certificates. -/
def Independent : List Nat → Prop
  | [] => True
  | p::T => 1<p ∧ Nat.gcd p (lcmList T)=1 ∧ Independent T

theorem Independent.positive (good : Independent L) (h : p∈L) : 1<p := by
  induction L with
  | nil => contradiction
  | cons x T ih =>
    rw [Independent] at good
    rcases List.mem_cons.mp h with rfl|w
    · exact good.1
    exact ih good.2.2 w

theorem Independent.distinct (good : Independent L) : L.Nodup := by
  induction L with
  | nil => exact .nil
  | cons p T ih =>
    rw [Independent] at good
    refine List.nodup_cons.mpr ⟨?_,ih good.2.2⟩
    intro e
    have := Nat.gcd_eq_left ((list_spec _ _).mp (Nat.dvd_refl _) p e)
    omega

private theorem bez_recombine {p m : Nat} (g : Nat.gcd p m=1) (x y : Int) :
    ∃ z : Int, (p:Int)∣z-x ∧ (m:Int)∣z-y := by
  obtain ⟨a,b,h⟩ := Tail.bezout p m
  rw [g,Int.ofNat_one] at h
  refine ⟨y+(m:Int)*(b*(x-y)),?_,?_⟩
  · have k := congrArg (fun t => t*(x-y)) h
    dsimp only at k
    rw [Int.one_mul,Int.add_mul,Int.mul_assoc,Int.mul_assoc] at k
    exact ⟨-(a*(x-y)),by rw [Int.mul_neg];omega⟩
  exact ⟨b*(x-y),by omega⟩

theorem Independent.crt (good : Independent L) (f : Nat → Int) :
    ∃ z : Int, ∀ p∈L, (p:Int)∣z-f p := by
  induction L with
  | nil => exact ⟨0,fun _ h => False.elim (by contradiction)⟩
  | cons p T ih =>
    rw [Independent] at good
    obtain ⟨y,hy⟩ := ih good.2.2
    obtain ⟨z,hz,e⟩ := bez_recombine good.2.1 (f p) y
    refine ⟨z,?_⟩
    intro q h
    rcases List.mem_cons.mp h with rfl|g
    · exact hz
    have u := Int.ofNat_dvd.mpr ((list_spec _ _).mp (Nat.dvd_refl _) q g)
    rw [show z-f q=z-y+(y-f q) by omega]
    exact Int.dvd_add (Int.dvd_trans u e) (hy _ g)

theorem Independent.late (good : Independent L) (f : Nat → Int) (T : Nat) :
    ∃ z≥T, ∀ p∈L, (p:Int)∣(z:Int)-f p := by
  obtain ⟨x,hx⟩ := good.crt f
  have pos : 0<lcmList L := list_pos L (fun p h => Nat.lt_trans (by decide : 0<1) (good.positive h))
  obtain ⟨b,_,s⟩ := signed_residue (show (0:Int)<↑(lcmList L) by omega) x
  refine ⟨b+lcmList L*T,by have := Nat.le_mul_of_pos_left T pos;omega,?_⟩
  intro p h
  have e := Int.ofNat_dvd.mpr ((list_spec _ _).mp (Nat.dvd_refl _) p h)
  have r := Int.dvd_add (Int.dvd_sub (hx _ h) (Int.dvd_trans e s))
    (Int.dvd_trans e (Int.dvd_mul_right _ (T:Int)))
  rw [Int.ofNat_add,Int.ofNat_mul]
  rwa [show (b:Int)+↑(lcmList L)*T-f p=x-f p-(x-b)+↑(lcmList L)*T by omega]

theorem same_mod {a b p : Nat} (e : (p:Int)∣(a:Int)-b) : a%p=b%p := by
  have g := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd e)
  omega

theorem invert {D : Int} (pos : 0<D) (pr : Prime p) (e : ¬(p:Int)∣D) (B : Int) :
    ∃ x : Int, ∀ z : Nat, (p:Int)∣(z:Int)-x → (p:Int)∣D*(z:Int)+B := by
  let n := D.toNat
  have eq : (n:Int)=D := by unfold n;omega
  have g : p.gcd n=1 := by
    rcases pr.2 _ (Nat.gcd_dvd_left p n) with h|h
    · exact h
    have k := Nat.gcd_dvd_right p n
    rw [h] at k
    exact False.elim (e (eq ▸ Int.ofNat_dvd.mpr k))
  obtain ⟨a,b,h⟩ := Tail.bezout p n
  rw [g,eq,Int.ofNat_one] at h
  refine ⟨-(b*B),?_⟩
  intro z hz
  have k := congrArg (fun t => t*B) h
  dsimp only at k
  rw [Int.one_mul,Int.add_mul,Int.mul_assoc,Int.mul_assoc] at k
  have u := Int.dvd_trans hz (Int.dvd_mul_left D _)
  rw [Int.mul_sub,Int.mul_neg] at u
  have r := Int.dvd_add u (Int.dvd_mul_right (p:Int) (a*B))
  rwa [show D*(z:Int)+B=D*z- -(D*(b*B))+p*(a*B) by omega]

theorem Independent.mix {P Q : List Nat} (good : Independent (Q++P))
    (phases : Nat → Nat) (D H : Nat → Int)
    (choose : ∀ p∈P, D p=0 ∨ Prime p ∧ 0<D p ∧ ¬(p:Int)∣D p) (T : Nat) :
    ∃ z≥T, (∀ q∈Q, z%q=phases q%q) ∧
      ∀ p∈P, D p≠0 → (p:Int)∣D p*(z:Int)+H p := by
  classical
  have h (p : Nat) : ∃ x : Int,
      (p∈Q → x=phases p) ∧
      (p∈P → D p≠0 → ∀ z : Nat, (p:Int)∣(z:Int)-x → (p:Int)∣D p*(z:Int)+H p) := by
    by_cases e : p∈P
    · have neq : p∉Q := by
        have d := good.distinct
        exact fun u => (List.pairwise_append.mp d).2.2 _ u _ e rfl
      rcases choose p e with m|⟨pr,pos,a⟩
      · exact ⟨0,fun u => False.elim (neq u),fun _ b => False.elim (b m)⟩
      obtain ⟨x,s⟩ := invert pos pr a (H p)
      exact ⟨x,fun u => False.elim (neq u),fun _ _ => s⟩
    exact ⟨phases p,fun _ => rfl,fun u => False.elim (e u)⟩
  obtain ⟨z,hz,r⟩ := good.late (fun p => Classical.choose (h p)) T
  refine ⟨z,hz,?_,?_⟩
  · intro q e
    have eq := r q (List.mem_append.mpr (.inl e))
    rw [(Classical.choose_spec (h q)).1 e] at eq
    exact same_mod eq
  exact fun p hp b => (Classical.choose_spec (h p)).2 hp b _ (r _ (List.mem_append.mpr (.inr hp)))

end ILR.Joint.Previsit
