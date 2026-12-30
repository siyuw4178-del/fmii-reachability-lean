import ILR.Bounds.ThinCost

namespace ILR.Joint.Direct.Thin
open Free
open Bridge (lcmList list_spec list_pos Fee Tiny absolute present square cube cubeRoot cube_spec
  heavy_light big_cost reduce_row absolute_bound overhead_power)
open Spectrum (Prime)
variable {a b c d i j k l n m x y r s t p q z Y K H0 : Nat} {A B C D' E : Row}
  {f : Nat × Nat → Nat × Nat → Nat}

/-- The graph overhead no longer depends on z. After dropping long vectors,
    the hand is funded by the two cut-boundary vectors. -/
theorem budget (top : Cap n K) (pos : 0<K) (hz : 0<z) (hn : 2≤n)
    (tail : n≤(s+1)*z) (cover : n*(n*n)≤period k) (hj : n<cube (j+1)) :
    cutValue n ≤ heavyFee n s j*(heavyFee n s j*fee n k j z K) := by
  obtain ⟨A,B,x,y,h,floor⟩ := Bridge.optimal hn
  obtain ⟨_,_,sz,_,_,_,side⟩ := h
  obtain ⟨C,ca,cov,ta,lc⟩ := heavy_light A z
  obtain ⟨D,db,cov',tb,ld⟩ := heavy_light B z
  have side' : Side x y C D := ⟨fun _ a => side.1 _ (ca a),fun _ b => side.2 _ (db b)⟩
  have small := tiny top pos hz (by omega) ta tb side' (by omega) cover hj
  have bills := absolute_bound side sz
  have left : Fee absolute (Bridge.largeRow A z) B (heavyFee n s j) :=
    big_cost bills (by omega) (by omega) (by omega) j hj
  have right : Fee (fun v u => absolute u v) (Bridge.largeRow B z) C (heavyFee n s j) :=
    big_cost (fun _ b _ a => bills _ (ca a) _ b) (by omega) (by omega) (by omega) j hj
  obtain ⟨P,hp,b,pay⟩ := left.join (right.join small.flip cov').flip cov
  exact Nat.le_trans (floor P hp (fun _ _ _ _ a b => Int.natAbs_dvd_natAbs.mp (pay _ a _ b))) b

def overhead (n z k j s : Nat) :=
  costH n s j + (costH n s j + (costH n (dirt k) j + (costH n 0 j + costS n z j)))

theorem pay {x y m z : Nat} (a : x≤2^i) (b : y≤m*2^z) : x*y≤m*2^(i+z) := by
  rw [Nat.pow_add,Nat.mul_left_comm m]
  exact Nat.mul_le_mul a b

theorem compare (top : Cap n K) (pos : 0<K) (hz : 0<z) (hn : 2≤n) :
    cutValue n ≤ K*2^overhead n z (gateCount n) (cubeRoot n) (n/z) := by
  have u := budget top pos hz hn (ceil hz n) (exposure n) (cube_spec n).2
  refine Nat.le_trans u ?_
  exact pay (toll _ _) (pay (toll _ _) (pay (toll _ _) (pay (toll _ _) (small_bits _ _ _ _))))

end ILR.Joint.Direct.Thin
