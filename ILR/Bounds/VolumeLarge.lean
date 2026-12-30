import ILR.Bounds.VolumeSixty

namespace ILR.Joint.Volume
open Free Spectrum
variable {a b c d i j k l n m x y r s t p q Y : Nat} {A B : Row} {L S : List Nat}

set_option maxHeartbeats 4000000

theorem check72 : 8 ≤ count 72 307 ∧ count 72 307 ≤ 10 := by
  have upper : count 72 307 < 11 := by apply volume_upper 127 7 <;> decide
  have lower : 8 ≤ count 72 307 := lower_list 1 1 [(7,1),(9,1),(11,1)] [(1,10),(1,12),(5,12)] [79,83,89,103,107,109,127,131]
    (by decide) (by simp [Side,det]) (by decide) (by decide)
  omega

theorem check84 : 9 ≤ count 84 372 ∧ count 84 372 ≤ 12 := by
  have upper : count 84 372 < 13 := by apply volume_upper 151 8 <;> decide
  have lower : 9 ≤ count 84 372 := lower_list 1 1 [(7,1),(9,2),(13,1)] [(2,13),(2,15),(4,15)] [89,101,103,113,127,131,167,191,193]
    (by decide) (by simp [Side,det]) (by decide) (by decide)
  omega

theorem check96 : 10 ≤ count 96 438 ∧ count 96 438 ≤ 14 := by
  have upper : count 96 438 < 15 := by apply volume_upper 167 8 <;> decide
  have lower : 10 ≤ count 96 438 := lower_list 1 1 [(14,1),(16,3)] [(1,7),(5,8),(1,10),(3,11),(3,13)] [97,107,109,113,139,151,157,167,179,199]
    (by decide) (by simp [Side,det]) (by decide) (by decide)
  omega


end ILR.Joint.Volume
