import ILR.Bounds.ExactSmall

namespace ILR.Joint.Volume
open Free Spectrum
variable {a b c d i j k l n m x y r s t p q Y : Nat} {A B : Row} {L S : List Nat}

set_option maxHeartbeats 4000000

theorem check24 : 2 ≤ count 24 76 ∧ count 24 76 ≤ 3 := by
  have upper : count 24 76 < 4 := by apply volume_upper 41 4 <;> decide
  have lower : 2 ≤ count 24 76 := lower_list 1 1 [(5,1)] [(1,6),(2,9)] [29,43]
    (by decide) (by simp [Side,det]) (by decide) (by decide)
  omega

theorem check25 : 2 ≤ count 25 80 ∧ count 25 80 ≤ 3 := by
  have upper : count 25 80 < 4 := by apply volume_upper 41 4 <;> decide
  have lower : 2 ≤ count 25 80 := lower_list 1 1 [(4,1)] [(1,8),(3,8)] [29,31]
    (by decide) (by simp [Side,det]) (by decide) (by decide)
  omega

theorem check26 : 2 ≤ count 26 84 ∧ count 26 84 ≤ 3 := by
  have upper : count 26 84 < 4 := by apply volume_upper 41 4 <;> decide
  have lower : 2 ≤ count 26 84 := lower_list 1 1 [(4,1)] [(1,8),(1,11)] [31,43]
    (by decide) (by simp [Side,det]) (by decide) (by decide)
  omega

theorem check27 : count 27 88 = 3 := by
  have upper : count 27 88 < 4 := by apply volume_upper 41 4 <;> decide
  have lower : 3 ≤ count 27 88 := lower_list 1 1 [(4,1),(6,1)] [(1,5),(1,8)] [29,31,47]
    (by decide) (by simp [Side,det]) (by decide) (by decide)
  omega

theorem check28 : 3 ≤ count 28 93 ∧ count 28 93 ≤ 4 := by
  have upper : count 28 93 < 5 := by apply volume_upper 43 5 <;> decide
  have lower : 3 ≤ count 28 93 := lower_list 1 1 [(8,1)] [(1,4),(3,4),(1,6)] [29,31,47]
    (by decide) (by simp [Side,det]) (by decide) (by decide)
  omega

theorem check29 : 3 ≤ count 29 97 ∧ count 29 97 ≤ 4 := by
  have upper : count 29 97 < 5 := by apply volume_upper 47 5 <;> decide
  have lower : 3 ≤ count 29 97 := lower_list 1 1 [(8,1)] [(1,4),(3,5),(1,6)] [31,37,47]
    (by decide) (by simp [Side,det]) (by decide) (by decide)
  omega

theorem check30 : 3 ≤ count 30 102 ∧ count 30 102 ≤ 4 := by
  have upper : count 30 102 < 5 := by apply volume_upper 47 5 <;> decide
  have lower : 3 ≤ count 30 102 := lower_list 1 1 [(8,1)] [(1,4),(3,5),(1,6)] [31,37,47]
    (by decide) (by simp [Side,det]) (by decide) (by decide)
  omega

theorem check31 : 3 ≤ count 31 106 ∧ count 31 106 ≤ 4 := by
  have upper : count 31 106 < 5 := by apply volume_upper 53 5 <;> decide
  have lower : 3 ≤ count 31 106 := lower_list 1 1 [(11,1)] [(1,4),(3,4),(2,5)] [41,43,53]
    (by decide) (by simp [Side,det]) (by decide) (by decide)
  omega

theorem check32 : 3 ≤ count 32 110 ∧ count 32 110 ≤ 4 := by
  have upper : count 32 110 < 5 := by apply volume_upper 53 5 <;> decide
  have lower : 3 ≤ count 32 110 := lower_list 1 1 [(9,2)] [(1,5),(2,5),(1,7)] [41,43,61]
    (by decide) (by simp [Side,det]) (by decide) (by decide)
  omega

theorem check33 : 3 ≤ count 33 115 ∧ count 33 115 ≤ 4 := by
  have upper : count 33 115 < 5 := by apply volume_upper 53 5 <;> decide
  have lower : 3 ≤ count 33 115 := lower_list 1 1 [(9,1)] [(2,5),(1,6),(1,8)] [43,53,71]
    (by decide) (by simp [Side,det]) (by decide) (by decide)
  omega

theorem check34 : count 34 119 = 4 := by
  have upper : count 34 119 < 5 := by apply volume_upper 53 5 <;> decide
  have lower : 4 ≤ count 34 119 := lower_list 1 1 [(6,1),(7,2)] [(1,7),(1,9)] [41,47,53,61]
    (by decide) (by simp [Side,det]) (by decide) (by decide)
  omega

theorem check35 : count 35 124 = 4 := by
  have upper : count 35 124 < 5 := by apply volume_upper 53 5 <;> decide
  have lower : 4 ≤ count 35 124 := lower_list 1 1 [(6,1),(6,5)] [(1,7),(1,8)] [37,41,43,47]
    (by decide) (by simp [Side,det]) (by decide) (by decide)
  omega

theorem check36 : 4 ≤ count 36 129 ∧ count 36 129 ≤ 5 := by
  have upper : count 36 129 < 6 := by apply volume_upper 59 5 <;> decide
  have lower : 4 ≤ count 36 129 := lower_list 1 1 [(5,1),(7,1)] [(3,8),(2,9)] [37,43,53,61]
    (by decide) (by simp [Side,det]) (by decide) (by decide)
  omega

theorem check37 : 4 ≤ count 37 133 ∧ count 37 133 ≤ 5 := by
  have upper : count 37 133 < 6 := by apply volume_upper 61 5 <;> decide
  have lower : 4 ≤ count 37 133 := lower_list 1 1 [(5,2),(7,2)] [(1,9),(2,9)] [41,43,59,61]
    (by decide) (by simp [Side,det]) (by decide) (by decide)
  omega

theorem check38 : 4 ≤ count 38 138 ∧ count 38 138 ≤ 5 := by
  have upper : count 38 138 < 6 := by apply volume_upper 61 5 <;> decide
  have lower : 4 ≤ count 38 138 := lower_list 1 1 [(5,1),(7,1)] [(2,9),(1,12)] [43,59,61,83]
    (by decide) (by simp [Side,det]) (by decide) (by decide)
  omega

theorem check39 : 4 ≤ count 39 142 ∧ count 39 142 ≤ 5 := by
  have upper : count 39 142 < 6 := by apply volume_upper 61 5 <;> decide
  have lower : 4 ≤ count 39 142 := lower_list 1 1 [(12,1)] [(1,4),(1,5),(1,6),(1,7)] [47,59,71,83]
    (by decide) (by simp [Side,det]) (by decide) (by decide)
  omega

theorem check40 : 4 ≤ count 40 147 ∧ count 40 147 ≤ 5 := by
  have upper : count 40 147 < 6 := by apply volume_upper 61 5 <;> decide
  have lower : 4 ≤ count 40 147 := lower_list 1 1 [(12,1)] [(1,4),(1,5),(1,6),(1,7)] [47,59,71,83]
    (by decide) (by simp [Side,det]) (by decide) (by decide)
  omega

theorem check41 : 4 ≤ count 41 152 ∧ count 41 152 ≤ 5 := by
  have upper : count 41 152 < 6 := by apply volume_upper 67 5 <;> decide
  have lower : 4 ≤ count 41 152 := lower_list 1 1 [(12,1)] [(1,4),(1,5),(1,6),(1,9)] [47,59,71,107]
    (by decide) (by simp [Side,det]) (by decide) (by decide)
  omega

theorem check42 : 4 ≤ count 42 156 ∧ count 42 156 ≤ 6 := by
  have upper : count 42 156 < 7 := by apply volume_upper 71 6 <;> decide
  have lower : 4 ≤ count 42 156 := lower_list 1 1 [(9,1)] [(2,5),(1,6),(2,7),(1,8)] [43,53,61,71]
    (by decide) (by simp [Side,det]) (by decide) (by decide)
  omega

theorem check43 : 4 ≤ count 43 161 ∧ count 43 161 ≤ 5 := by
  have upper : count 43 161 < 6 := by apply volume_upper 71 5 <;> decide
  have lower : 4 ≤ count 43 161 := lower_list 1 1 [(12,1)] [(1,4),(1,5),(1,6),(1,11)] [47,59,71,131]
    (by decide) (by simp [Side,det]) (by decide) (by decide)
  omega


end ILR.Joint.Volume
