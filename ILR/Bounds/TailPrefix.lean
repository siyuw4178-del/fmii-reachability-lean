import ILR.Bounds.TailTag
namespace ILR.Joint.Tail
open Free Spectrum
open Bridge (Slot red blue shade_len mstep lcmList list_spec list_pos slots slots_len
  front front_zero front_bound aligned_prefix residual color_step ramp front_step)
open Direct (addR addL scaleR scaleL bound afford after_setup)
open Kink (order pay positive cancel order_spec)
variable {a b c d i j k l n m x y r s t p q z g Z Y h D : Nat} {A B : Row} {K : Int}


def rev (Y d c i : Nat) :=
  rampR d c (tip Y d c) (i%(d+c)) + c*(i/(d+c))

def bent (Y d c i : Nat) := i-rev Y d c i
def edge (Y d c j : Nat) : Bool :=
  decide (rampR d c (tip Y d c) j < rampR d c (tip Y d c) (j+1))

theorem rev_bound (v : 0<d+c) (Y i : Nat) : rev Y d c i≤i := by
  have m := (atom (z:=tip Y d c) (Nat.le_of_lt (Nat.mod_lt i v))).2.1
  have h := Nat.mod_add_div i (d+c)
  rw [Nat.add_mul] at h
  unfold rev;omega

theorem rev_zero (Y d c : Nat) : rev Y d c 0=0 := by simp [rev,zero]

theorem rev_first (h : r<d+c) (Y : Nat) : rev Y d c r=rampR d c (tip Y d c) r := by
  simp [rev,Nat.mod_eq_of_lt h,Nat.div_eq_of_lt h]

theorem rev_end (v : 0<d+c) (Y : Nat) : rev Y d c (d+c)=c := by
  simp [rev,Nat.div_self v,zero]

theorem rev_next (v : 0<d+c) (Y j : Nat) :
    rev Y d c (j+1)=rampR d c (tip Y d c) (j%(d+c)+1)+c*(j/(d+c)) := by
  have h := Nat.mod_lt j v
  have f := Nat.mod_add_div j (d+c)
  have g := Nat.mod_add_div (j+1) (d+c)
  rw [rev,←mstep]
  rw [←mstep] at g
  by_cases i : j%(d+c)+1<d+c
  · have e : (j+1)/(d+c)=j/(d+c) := by
      apply Nat.eq_of_mul_eq_mul_left v
      rw [Nat.mod_eq_of_lt i] at g
      omega
    rw [Nat.mod_eq_of_lt i,e]
  have m : j%(d+c)+1=d+c := by omega
  have e : (j+1)/(d+c)=j/(d+c)+1 := by
    apply Nat.eq_of_mul_eq_mul_left v
    rw [m,Nat.mod_self] at g
    rw [Nat.mul_succ];omega
  rw [m,Nat.mod_self,zero,end_lap,e,Nat.mul_succ];omega

theorem rev_step (v : 0<d+c) (Y j : Nat) :
    rev Y d c j ≤ rev Y d c (j+1) ∧ rev Y d c (j+1)≤rev Y d c j+1 := by
  have e := move v (tip Y d c) (j%(d+c))
  rw [rev_next v,rev];omega

theorem rev_res (v : 0<d+c) (Y i : Nat) :
    rev Y d c i = rev Y d c (i%(d+c))+c*(i/(d+c)) ∧
    bent Y d c i = bent Y d c (i%(d+c))+d*(i/(d+c)) := by
  have f := Nat.mod_add_div i (d+c)
  rw [Nat.add_mul] at f
  have g := rev_bound v Y i
  have h := rev_bound v Y (i%(d+c))
  have e : rev Y d c i=rev Y d c (i%(d+c))+c*(i/(d+c)) := by
    rw [rev_first (Nat.mod_lt i v) Y];rfl
  exact ⟨e,by unfold bent;omega⟩

theorem bent_zero (Y d c : Nat) : bent Y d c 0=0 := by simp [bent]

theorem bent_bound (_ : 0<d+c) (Y i : Nat) : bent Y d c i≤i := Nat.sub_le _ _

theorem straight (v : 0<d+c) (Y i : Nat) : i-bent Y d c i=rev Y d c i := by
  unfold bent;have := rev_bound v Y i;omega

theorem bent_end (v : 0<d+c) (Y : Nat) : bent Y d c (d+c)=d := by
  rw [bent,rev_end v];omega

theorem bent_turn (d0 : 0<d) (c0 : 0<c) (Y j : Nat) :
    j+1-bent Y d c (j+1) = (j-bent Y d c j)+red (edge Y d c (j%(d+c))) ∧
    bent Y d c (j+1) = bent Y d c j+blue (edge Y d c (j%(d+c))) := by
  have v : 0<d+c := by omega
  have e := move v (tip Y d c) (j%(d+c))
  have r := rev_bound v Y j
  rw [straight v,straight v]
  simp only [bent,rev_next v,edge,red,blue,decide_eq_true_eq]
  rw [rev] at r ⊢
  split <;> omega

theorem small_suffix (h : r<d+c) (Y : Nat) :
    r-bent Y d c r≤c ∧ bent Y d c r≤d := by
  rw [straight (by omega : 0<d+c),bent,rev_first h]
  have g := atom (z:=tip Y d c) (Nat.le_of_lt h)
  exact ⟨g.1,g.2.2⟩

theorem proj_le (v : 0<d+c) (Y i : Nat) : det (rev Y d c i) (bent Y d c i) c d ≤ 2*(↑(d+c):Int) := by
  obtain ⟨hr,hb⟩ := rev_res v Y i
  have w : det c d c d=0 := by simp [det,Int.mul_comm]
  rw [hr,hb,addL,scaleL,w,Int.zero_mul,Int.add_zero,bent,rev_first (Nat.mod_lt i v)]
  exact (base (z:=tip Y d c) (Nat.le_of_lt (Nat.mod_lt i v))).2

end ILR.Joint.Tail
