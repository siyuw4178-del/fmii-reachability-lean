import ILR.Bounds.ExactMiddle

namespace ILR.Joint.Volume
open Free Spectrum
variable {a b c d i j k l n m x y r s t p q Y : Nat} {A B : Row} {L S : List Nat}

set_option maxHeartbeats 4000000

theorem check44 : 5 ≤ count 44 166 ∧ count 44 166 ≤ 6 := by
  have upper : count 44 166 < 7 := by apply volume_upper 73 6 <;> decide
  have lower : 5 ≤ count 44 166 := lower_list 1 1 [(6,1),(8,1)] [(1,6),(1,9),(1,10)] [47,53,59,71,79]
    (by decide) (by simp [Side,det]) (by decide) (by decide)
  omega

theorem check45 : 5 ≤ count 45 171 ∧ count 45 171 ≤ 6 := by
  have upper : count 45 171 < 7 := by apply volume_upper 73 6 <;> decide
  have lower : 5 ≤ count 45 171 := lower_list 1 1 [(6,1),(8,1)] [(1,6),(1,9),(1,10)] [47,53,59,71,79]
    (by decide) (by simp [Side,det]) (by decide) (by decide)
  omega

theorem check46 : 5 ≤ count 46 176 ∧ count 46 176 ≤ 6 := by
  have upper : count 46 176 < 7 := by apply volume_upper 73 6 <;> decide
  have lower : 5 ≤ count 46 176 := lower_list 1 1 [(6,1),(8,1)] [(1,8),(1,9),(1,10)] [47,53,59,71,79]
    (by decide) (by simp [Side,det]) (by decide) (by decide)
  omega

theorem check47 : 5 ≤ count 47 180 ∧ count 47 180 ≤ 6 := by
  have upper : count 47 180 < 7 := by apply volume_upper 79 6 <;> decide
  have lower : 5 ≤ count 47 180 := lower_list 1 1 [(8,1),(10,1)] [(1,6),(3,7),(1,9)] [53,59,67,71,89]
    (by decide) (by simp [Side,det]) (by decide) (by decide)
  omega

theorem check48 : 5 ≤ count 48 185 ∧ count 48 185 ≤ 6 := by
  have upper : count 48 185 < 7 := by apply volume_upper 79 6 <;> decide
  have lower : 5 ≤ count 48 185 := lower_list 1 1 [(6,1),(8,1)] [(3,8),(1,9),(1,10)] [53,59,61,71,79]
    (by decide) (by simp [Side,det]) (by decide) (by decide)
  omega

theorem check49 : 5 ≤ count 49 190 ∧ count 49 190 ≤ 6 := by
  have upper : count 49 190 < 7 := by apply volume_upper 79 6 <;> decide
  have lower : 5 ≤ count 49 190 := lower_list 1 1 [(6,1),(8,1)] [(3,8),(1,9),(1,10)] [53,59,61,71,79]
    (by decide) (by simp [Side,det]) (by decide) (by decide)
  omega

theorem check50 : 5 ≤ count 50 195 ∧ count 50 195 ≤ 7 := by
  have upper : count 50 195 < 8 := by apply volume_upper 83 6 <;> decide
  have lower : 5 ≤ count 50 195 := lower_list 2 1 [(18,1)] [(1,3),(1,4),(5,4),(1,5),(1,6)] [53,67,71,89,107]
    (by decide) (by simp [Side,det]) (by decide) (by decide)
  omega

theorem check51 : 5 ≤ count 51 200 ∧ count 51 200 ≤ 7 := by
  have upper : count 51 200 < 8 := by apply volume_upper 83 6 <;> decide
  have lower : 5 ≤ count 51 200 := lower_list 2 1 [(18,1)] [(1,3),(1,4),(5,4),(1,5),(1,6)] [53,67,71,89,107]
    (by decide) (by simp [Side,det]) (by decide) (by decide)
  omega

theorem check52 : 5 ≤ count 52 205 ∧ count 52 205 ≤ 7 := by
  have upper : count 52 205 < 8 := by apply volume_upper 83 6 <;> decide
  have lower : 5 ≤ count 52 205 := lower_list 1 1 [(18,1)] [(1,3),(1,4),(1,5),(1,6),(1,10)] [53,71,89,107,179]
    (by decide) (by simp [Side,det]) (by decide) (by decide)
  omega

theorem check53 : 6 ≤ count 53 210 ∧ count 53 210 ≤ 7 := by
  have upper : count 53 210 < 8 := by apply volume_upper 89 6 <;> decide
  have lower : 6 ≤ count 53 210 := lower_list 1 1 [(10,1),(12,1)] [(1,6),(1,9),(1,11)] [59,71,89,107,109,131]
    (by decide) (by simp [Side,det]) (by decide) (by decide)
  omega

theorem check54 : 6 ≤ count 54 215 ∧ count 54 215 ≤ 7 := by
  have upper : count 54 215 < 8 := by apply volume_upper 89 6 <;> decide
  have lower : 6 ≤ count 54 215 := lower_list 1 1 [(9,2),(12,1)] [(1,7),(1,9),(1,11)] [61,79,83,97,107,131]
    (by decide) (by simp [Side,det]) (by decide) (by decide)
  omega

theorem check55 : 6 ≤ count 55 220 ∧ count 55 220 ≤ 8 := by
  have upper : count 55 220 < 9 := by apply volume_upper 97 6 <;> decide
  have lower : 6 ≤ count 55 220 := lower_list 1 1 [(8,5),(10,1)] [(1,8),(1,9),(1,11)] [59,67,79,83,89,109]
    (by decide) (by simp [Side,det]) (by decide) (by decide)
  omega

theorem check56 : 6 ≤ count 56 225 ∧ count 56 225 ≤ 8 := by
  have upper : count 56 225 < 9 := by apply volume_upper 97 6 <;> decide
  have lower : 6 ≤ count 56 225 := lower_list 1 1 [(8,5),(10,1)] [(1,8),(1,9),(1,11)] [59,67,79,83,89,109]
    (by decide) (by simp [Side,det]) (by decide) (by decide)
  omega

theorem check57 : 6 ≤ count 57 230 ∧ count 57 230 ≤ 8 := by
  have upper : count 57 230 < 9 := by apply volume_upper 97 6 <;> decide
  have lower : 6 ≤ count 57 230 := lower_list 1 1 [(7,1),(11,1)] [(2,9),(3,10),(1,12)] [61,67,83,97,107,131]
    (by decide) (by simp [Side,det]) (by decide) (by decide)
  omega

theorem check58 : 6 ≤ count 58 235 ∧ count 58 235 ≤ 8 := by
  have upper : count 58 235 < 9 := by apply volume_upper 97 6 <;> decide
  have lower : 6 ≤ count 58 235 := lower_list 1 1 [(6,1),(9,1)] [(1,10),(1,12),(5,12)] [59,67,71,89,103,107]
    (by decide) (by simp [Side,det]) (by decide) (by decide)
  omega

theorem check59 : 6 ≤ count 59 240 ∧ count 59 240 ≤ 8 := by
  have upper : count 59 240 < 9 := by apply volume_upper 101 6 <;> decide
  have lower : 6 ≤ count 59 240 := lower_list 1 1 [(7,2),(8,1)] [(1,9),(5,11),(1,13)] [61,67,71,83,89,103]
    (by decide) (by simp [Side,det]) (by decide) (by decide)
  omega

theorem check60 : 6 ≤ count 60 245 ∧ count 60 245 ≤ 8 := by
  have upper : count 60 245 < 9 := by apply volume_upper 101 6 <;> decide
  have lower : 6 ≤ count 60 245 := lower_list 1 1 [(7,2),(8,1)] [(1,9),(5,11),(1,13)] [61,67,71,83,89,103]
    (by decide) (by simp [Side,det]) (by decide) (by decide)
  omega


end ILR.Joint.Volume
