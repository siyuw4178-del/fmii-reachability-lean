import ILR.Bounds.Drop

namespace ILR.Joint.Volume
open Free Spectrum
variable {a b c d i j k l n m x y r s t p q Y : Nat} {A B : Row} {L S : List Nat}

set_option maxHeartbeats 4000000

theorem check1 : count 1 0 = 0 := by
  have upper : count 1 0 < 1 := by apply volume_upper 2 2 <;> decide
  omega

theorem check2 : count 2 1 = 0 := by
  have upper : count 2 1 < 1 := by apply volume_upper 3 2 <;> decide
  omega

theorem check3 : count 3 3 = 0 := by
  have upper : count 3 3 < 1 := by apply volume_upper 5 2 <;> decide
  omega

theorem check4 : count 4 5 = 0 := by
  have upper : count 4 5 < 1 := by apply volume_upper 5 2 <;> decide
  omega

theorem check5 : count 5 8 = 0 := by
  have upper : count 5 8 < 1 := by apply volume_upper 7 2 <;> decide
  omega

theorem check6 : count 6 10 = 0 := by
  have upper : count 6 10 < 1 := by apply volume_upper 7 2 <;> decide
  omega

theorem check7 : count 7 13 = 0 := by
  have upper : count 7 13 < 1 := by apply volume_upper 11 2 <;> decide
  omega

theorem check8 : count 8 16 = 0 := by
  have upper : count 8 16 < 1 := by apply volume_upper 11 2 <;> decide
  omega

theorem check9 : count 9 19 = 1 := by
  have upper : count 9 19 < 2 := by apply volume_upper 13 3 <;> decide
  have lower : 1 ≤ count 9 19 := lower_list 1 1 [(3,1)] [(1,4)] [11]
    (by decide) (by simp [Side,det]) (by decide) (by decide)
  omega

theorem check10 : count 10 23 = 1 := by
  have upper : count 10 23 < 2 := by apply volume_upper 13 3 <;> decide
  have lower : 1 ≤ count 10 23 := lower_list 1 1 [(2,1)] [(1,6)] [11]
    (by decide) (by simp [Side,det]) (by decide) (by decide)
  omega

theorem check11 : count 11 26 = 1 := by
  have upper : count 11 26 < 2 := by apply volume_upper 17 3 <;> decide
  have lower : 1 ≤ count 11 26 := lower_list 1 1 [(2,1)] [(1,7)] [13]
    (by decide) (by simp [Side,det]) (by decide) (by decide)
  omega

theorem check12 : count 12 29 = 1 := by
  have upper : count 12 29 < 2 := by apply volume_upper 17 3 <;> decide
  have lower : 1 ≤ count 12 29 := lower_list 1 1 [(2,1)] [(1,7)] [13]
    (by decide) (by simp [Side,det]) (by decide) (by decide)
  omega

theorem check13 : count 13 33 = 1 := by
  have upper : count 13 33 < 2 := by apply volume_upper 19 3 <;> decide
  have lower : 1 ≤ count 13 33 := lower_list 1 1 [(2,1)] [(1,9)] [17]
    (by decide) (by simp [Side,det]) (by decide) (by decide)
  omega

theorem check14 : count 14 36 = 1 := by
  have upper : count 14 36 < 2 := by apply volume_upper 19 3 <;> decide
  have lower : 1 ≤ count 14 36 := lower_list 1 1 [(2,1)] [(1,10)] [19]
    (by decide) (by simp [Side,det]) (by decide) (by decide)
  omega

theorem check15 : count 15 40 = 1 := by
  have upper : count 15 40 < 2 := by apply volume_upper 19 3 <;> decide
  have lower : 1 ≤ count 15 40 := lower_list 1 1 [(2,1)] [(1,10)] [19]
    (by decide) (by simp [Side,det]) (by decide) (by decide)
  omega

theorem check16 : count 16 44 = 2 := by
  have upper : count 16 44 < 3 := by apply volume_upper 23 4 <;> decide
  have lower : 2 ≤ count 16 44 := lower_list 1 1 [(6,1)] [(1,3),(1,4)] [17,23]
    (by decide) (by simp [Side,det]) (by decide) (by decide)
  omega

theorem check17 : count 17 48 = 1 := example17

theorem check18 : count 18 52 = 2 := by
  have upper : count 18 52 < 3 := by apply volume_upper 29 4 <;> decide
  have lower : 2 ≤ count 18 52 := lower_list 1 1 [(4,1)] [(1,5),(1,6)] [19,23]
    (by decide) (by simp [Side,det]) (by decide) (by decide)
  omega

theorem check19 : count 19 55 = 2 := by
  have upper : count 19 55 < 3 := by apply volume_upper 31 4 <;> decide
  have lower : 2 ≤ count 19 55 := lower_list 1 1 [(6,1)] [(1,4),(1,5)] [23,29]
    (by decide) (by simp [Side,det]) (by decide) (by decide)
  omega

theorem check20 : count 20 59 = 2 := by
  have upper : count 20 59 < 3 := by apply volume_upper 31 4 <;> decide
  have lower : 2 ≤ count 20 59 := lower_list 1 1 [(5,1)] [(2,5),(1,6)] [23,29]
    (by decide) (by simp [Side,det]) (by decide) (by decide)
  omega

theorem check21 : count 21 63 = 2 := by
  have upper : count 21 63 < 3 := by apply volume_upper 31 4 <;> decide
  have lower : 2 ≤ count 21 63 := lower_list 1 1 [(4,1)] [(1,6),(1,8)] [23,31]
    (by decide) (by simp [Side,det]) (by decide) (by decide)
  omega

theorem check22 : count 22 68 = 2 := by
  have upper : count 22 68 < 3 := by apply volume_upper 31 4 <;> decide
  have lower : 2 ≤ count 22 68 := lower_list 1 1 [(4,1)] [(1,6),(1,8)] [23,31]
    (by decide) (by simp [Side,det]) (by decide) (by decide)
  omega

theorem check23 : count 23 72 = 2 := by
  have upper : count 23 72 < 3 := by apply volume_upper 37 4 <;> decide
  have lower : 2 ≤ count 23 72 := lower_list 1 1 [(6,1)] [(1,5),(1,9)] [29,53]
    (by decide) (by simp [Side,det]) (by decide) (by decide)
  omega

theorem nonmonotone : count 17 48 < count 16 44 := by rw [check17,check16];decide

end ILR.Joint.Volume
