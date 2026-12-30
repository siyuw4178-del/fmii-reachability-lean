import ILR.Bounds.RankedDAG

namespace ILR.Sanity

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

/-- First-stage three-state example: inject red into 0, then 0 -blue-> 1
and 1 -red-> 2. Matrix e_1/e_2/e_3 correspond to 0/1/2. -/
def chain : Graph 3 :=
  ⟨fun u v => decide (u = 1 ∧ v = 2), fun u v => decide (u = 0 ∧ v = 1)⟩
def chainInput : Inputs 3 1 := fun _ => ⟨single 0, empty⟩

example :
    IsPoint (reachSet chain 1 1 (single 0)) 2 ∧
    IsPoint (inputSet chain (chainInput 0) 1 0) 0 ∧
    IsPoint (inputSet chain (chainInput 0) 1 1) 1 ∧
    IsPoint (inputSet chain (chainInput 0) 2 1) 2 ∧
    IsReachableIn chain chainInput 3 ∧ ¬ IsReachableIn chain chainInput 2 := by decide

/-- Three-state mixed-column regression: blue 0->1 and red 1->2. The single
channel injects to 0 by red and 1 by blue. At (1,1) the same input gives {1,2}. -/
def mixed : Graph 3 := chain
def mixedInput : Inputs 3 1 := fun _ => ⟨single 0, single 1⟩

example :
    (∀ v : Fin 3, inputSet mixed (mixedInput 0) 1 1 v = decide (v = 1 ∨ v = 2)) ∧
    IsPoint (inputSet mixed (mixedInput 0) 2 1) 2 ∧
    IsReachableIn mixed mixedInput 3 ∧ ¬ IsReachableIn mixed mixedInput 2 := by decide

def firstThreeLayers : List (Nat × Nat) :=
  [(0,0),(1,0),(0,1),(2,0),(1,1),(0,2),(3,0),(2,1),(1,2),(0,3)]

def cells (S : Support 3) : List (Fin 3) := (List.finRange 3).filter S

example :
    firstThreeLayers.map (fun ij => cells (inputSet chain (chainInput 0) ij.1 ij.2)) =
    [[],[0],[],[],[1],[],[],[2],[],[]] := by decide

example :
    firstThreeLayers.map (fun ij => cells (inputSet mixed (mixedInput 0) ij.1 ij.2)) =
    [[],[0],[1],[],[1,2],[],[],[2],[],[]] := by decide

end ILR.Sanity
