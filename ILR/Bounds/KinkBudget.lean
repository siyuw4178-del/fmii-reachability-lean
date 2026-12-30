import ILR.Bounds.KinkCost

namespace ILR.Joint.Kink.Thin
open Free
open Bridge (lcmList list_spec list_pos Fee Tiny absolute present square cube cubeRoot cube_spec
  heavy_light big_cost reduce_row absolute_bound overhead_power row_payment count_large largeRow)
open Direct (heavyFee toll wages costH bits mulbits)
open Direct.Thin (dirt gateCount free_up borders line exposure)
variable {a b c d i j k l n m x y r s t p q z u v h K P : Nat} {A B C E : Row}

def fullFee (n k j z h K : Nat) :=
  heavyFee n (dirt k) j*(heavyFee n 0 j*partialFee n j z h K)

theorem crop (top : Cap n K) (pos : 0<K) (hz : 0<z) (hn : 0<n)
    (side : Side x y A B)
    (space : mass A+mass B≤n)
    (cover : n*(n*n)≤period k) (hj : n<cube (j+1)) (h0 : n≤(h+1)*(h+1)) :
    Fee absolute A B (fullFee n k j z h K) := by
  by_cases empty : A=[] ∨ B=[]
  · refine ⟨1,by decide,?_,?_⟩
    · unfold fullFee partialFee heavyFee stripFee
      repeat first | apply Nat.mul_pos | apply Nat.pow_pos | exact pos | exact period_pos _ |
        exact Nat.succ_pos _
    rcases empty with rfl|rfl <;> simp
  obtain ⟨a,b,ha⟩ := present (show A≠[] from fun h => empty (.inl h))
  obtain ⟨c,d,hb⟩ := present (show B≠[] from fun h => empty (.inr h))
  obtain ⟨a',b',c',d',u,v,_,_,rays⟩ := borders side ha hb
  obtain ⟨C,U,ua,ca,ap,uc,ms,up⟩ := free_up u (dirt k)
    (fun _ h => (strict_length (side.1 _ h)).1)
  obtain ⟨D,V,vb,db,bp,vc,mt,vp⟩ := free_up v 0
    (fun _ h => (strict_length (side.2 _ h)).2)
  have z' : Side (a'+c') (b'+d') C D :=
    ⟨fun _ h => rays.1 _ (ca h),fun _ h => rays.2 _ (db h)⟩
  have p := fit top pos hz hn 
    z' (fun ne ne' => by have := up ne;have := vp ne';omega) cover hj h0
  have h := absolute_bound side space
  have l : Fee absolute U B (heavyFee n (dirt k) j) :=
    line (fun _ e _ g => h _ (ua e) _ g) hn uc (by omega) j hj
  have r : Fee (fun v u => absolute u v) V C (heavyFee n 0 j) :=
    line (fun _ e _ g => h _ (ca g) _ (vb e)) hn vc (by omega) j hj
  exact l.join (r.join p.flip bp).flip ap


theorem budget (top : Cap n K) (pos : 0<K) (hz : 0<z) (hn : 2≤n)
    (cover : n*(n*n)≤period k) (hj : n<cube (j+1)) (h0 : n≤(h+1)*(h+1)) :
    cutValue n ≤ fullFee n k j z h K := by
  obtain ⟨A,B,x,y,w,floor⟩ := Bridge.optimal hn
  obtain ⟨_,_,sz,_,_,_,side⟩ := w
  obtain ⟨P,hp,b,pay⟩ := crop top pos hz (by omega) side sz cover hj h0
  exact Nat.le_trans (floor P hp (fun _ _ _ _ a b => Int.natAbs_dvd_natAbs.mp (pay _ a _ b))) b

def stripBits (n z h : Nat) := 3*(4*z)+bits n*(2*(5*(h+1)*(n/z+1)))
def overhead (n z k j h : Nat) :=
  costH n (dirt k) j + (costH n 0 j +
  (costH n 0 j+10+(stripBits n z h)+(costH n 0 j+costH n 0 j)))

theorem fee_bits (n k j z h K : Nat) : fullFee n k j z h K≤K*2^overhead n z k j h := by
  apply Direct.Thin.pay (toll _ _)
  apply Direct.Thin.pay (toll _ _)
  unfold partialFee
  have g : heavyFee n 0 j*heavyFee n 0 j≤2^(costH n 0 j+costH n 0 j) :=
    mulbits (toll _ _) (toll _ _)
  have h' : stripFee n z h≤2^stripBits n z h :=
    mulbits (Nat.le_refl _) (toll _ _)
  have p : heavyFee n 0 j*840≤2^(costH n 0 j+10) :=
    mulbits (toll _ _) (by decide : 840≤2^10)
  rw [Nat.mul_comm (heavyFee n 0 j) K, Nat.mul_assoc K, Nat.mul_assoc K, Nat.mul_assoc K]
  exact Nat.mul_le_mul_left K (mulbits (mulbits p h') g)

theorem compare (top : Cap n K) (pos : 0<K) (hz : 0<z) (hn : 2≤n)
    (h0 : n≤(h+1)*(h+1)) :
    cutValue n ≤ K*2^overhead n z (gateCount n) (cubeRoot n) h := by
  have u := budget top pos hz hn (exposure n) (cube_spec n).2 h0
  exact Nat.le_trans u (fee_bits _ _ _ _ _ _)

end ILR.Joint.Kink.Thin
