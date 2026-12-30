import ILR.Bounds.CountBudget
import ILR.Bounds.FillSquare
import ILR.Bounds.PrevisitHit
namespace ILR.Joint.Previsit
open Free Spectrum
open Bridge (lcmList list_spec list_pos Fee Tiny absolute present square cube cubeRoot cube_spec
  heavy_light big_cost reduce_row absolute_bound overhead_power)
variable {a b c d i j k l n m x y r s t p q z h Y K : Nat} {A B C D : Row} {L S : List Nat}
  {u v : Nat × Nat}


namespace Fast

/-- A weak but explicit substitute for Bertrand, using the already audited
period estimates. -/
theorem next_prime (g : 20≤z) : ∃ p, Prime p ∧ z<p ∧ p≤20*z := by
  apply Classical.byContradiction
  intro miss
  have lim : period (20*z) ∣ period z^3 := by
    apply Binomial.covers
    intro t u v
    apply cubed (by omega) u (Nat.le_trans v (Nat.mul_le_mul_right z g))
    intro q pr d
    exact Nat.le_of_not_lt (fun h => miss ⟨q,pr,h,Nat.le_trans (Nat.le_of_dvd u d) v⟩)
  have low : 2^(9*z+1) ≤ period (20*z) := Bridge.period_ge (by omega)
  have high := Nat.pow_le_pow_left (Binomial.period_le z) 3
  rw [←Nat.pow_mul] at high
  have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    (Nat.le_trans low (Nat.le_trans (Nat.le_of_dvd (Nat.pow_pos (period_pos _)) lim) high))
  omega

theorem stock (r z : Nat) (g : 20≤z) :
    ∃ L : List Nat, L.Nodup ∧ L.length=r ∧ z^r≤volume L ∧
      ∀ p∈L, Prime p ∧ z<p ∧ p ≤ 20^r*z := by
  induction r generalizing z with
  | zero => exact ⟨[],by simp,rfl,by simp [volume],by simp⟩
  | succ r ih =>
    obtain ⟨p,pr,lo,hi⟩ := next_prime g
    obtain ⟨L,nd,sz,vol,eq⟩ := ih p (by omega)
    have pos : 1 ≤ 20^r := Nat.pow_pos (by decide)
    have a := Nat.mul_le_mul_right p pos
    have b := Nat.mul_le_mul_left (20^r) hi
    rw [Nat.one_mul] at a
    rw [←Nat.mul_assoc,←Nat.pow_succ] at b
    refine ⟨p::L,List.nodup_cons.mpr ⟨fun h => Nat.lt_irrefl _ (eq _ h).2.1,nd⟩,
      by simp [sz],?_,?_⟩
    · rw [Nat.pow_succ,Nat.mul_comm,volume]
      exact Nat.mul_le_mul (by omega) (Nat.le_trans (Nat.pow_le_pow_left (by omega) _) vol)
    intro q hq
    rcases List.mem_cons.mp hq with rfl|e
    · exact ⟨pr,lo,Nat.le_trans a b⟩
    obtain ⟨s,x,y⟩ := eq _ e
    exact ⟨s,by omega,Nat.le_trans y b⟩

end Fast
end ILR.Joint.Previsit
