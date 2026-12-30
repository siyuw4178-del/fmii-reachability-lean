import ILR.Bounds.ReinvestApprox
/-! One denominator from a small common palette and one cheap private
    numerator encode any required determinant up to the size scale. -/
namespace ILR.Joint.Reinvest
open Free
variable {a b c d i j k l m n p q r s t u v x y z h K Q D R L P : Nat} {A B C E M : Row}

def orient (x y q a b D r : Nat) :=
  0<det a b x y ∧ 0<det x y 1 q ∧ 2*(a+b)≤r ∧ (D:Int) ∣ det a b 1 q

def mark (x y : Nat) := y/x+1
def center (Q K : Nat) := Q+256*K

theorem rightward (hx : 0<x) (h : mark x y≤q) : 0<det x y 1 q := by
  have e := (Nat.div_lt_iff_lt_mul hx).mp (show y/x<q from h)
  rw [Nat.mul_comm] at e
  rw [det,←Int.ofNat_mul,Int.ofNat_one,Int.mul_one];omega

theorem device (hx : 0<x) (h : mark x y≤q) (f : b*x<a*y) (l : 2*(a+b)≤r)
    (e : a*q=m*D+b) : orient x y q a b D r := by
  refine ⟨?_,rightward hx h,l,?_⟩
  · rw [det,←Int.ofNat_mul,←Int.ofNat_mul];omega
  rw [det,←Int.ofNat_mul,Int.ofNat_one,Int.mul_one,e,Int.ofNat_add,Int.add_sub_cancel]
  exact Int.ofNat_dvd.mpr (Nat.dvd_mul_left _ _)

theorem broad (hx : 0<x) (xy : x≤y) (hr : 64≤r) (lo : r*r≤D)
    (hi : D<4*(r*r)) (near : mark x y≤r) :
    ∃a b t, t≤1024 ∧ mark x y≤32*r-t ∧ orient x y (32*r-t) a b D r := by
  let a := D/(32*r)+1
  have u := Nat.div_add_mod D (32*r)
  have v := Nat.mod_lt D (by omega : 0<32*r)
  have ap : 0<a := Nat.succ_pos _
  have g : a*(32*r)=32*r*(D/(32*r))+32*r := by rw [Nat.mul_comm];simp [a,Nat.mul_succ]
  have s : 4*a≤r := by
    have h := (Nat.div_lt_iff_lt_mul (by omega : 0<32*r)).mpr
      (show D < r/4*(32*r) by
        have l := Nat.mul_le_mul_right r (show r≤8*(r/4) by omega)
        rw [Nat.mul_assoc] at l
        rw [Nat.mul_left_comm];omega)
    unfold a;omega
  have l : r≤32*a := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<r by omega)
    rw [Nat.mul_comm a (32*r),Nat.mul_assoc 32 r a,Nat.mul_comm r a] at g
    rw [Nat.mul_assoc]
    omega
  let w := a*(32*r)-D
  have wle : w≤1024*a := by unfold w;omega
  let t := w/a
  let b := w%a
  have z : t≤1024 := Nat.le_of_mul_le_mul_right (Nat.le_trans (Nat.div_mul_le_self _ _) wle) ap
  have ba : b<a := Nat.mod_lt w ap
  have line : b*x<a*y := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ba hx)
    (Nat.mul_le_mul_left _ xy)
  have f : mark x y≤32*r-t := by omega
  refine ⟨a,b,t,z,f,device (m:=1) hx f line (by omega) ?_⟩
  have p : a*t+b=w := Nat.div_add_mod _ _
  have m := Nat.mul_le_mul_left a (show t≤32*r by omega)
  have eq : w+D=a*(32*r) := by unfold w;omega
  rw [Nat.mul_sub,Nat.one_mul]
  omega

theorem thin (hx : 0<x) (hr : 64≤r) (hd : 0<D)
    (hi : D<4*(r*r)) (far : r<mark x y) (lim : r≤K) :
    ∃a b h t, 2^h≤K ∧ t≤512 ∧
      orient x y (center (mark x y) K + 256*2^h - t*2^h) a b D r := by
  let z := center (mark x y) K
  have sz : 256*r≤z := by unfold z center;omega
  obtain ⟨a,m,ap,l,_,e,f⟩ := signed hr hd hi sz
  obtain ⟨h,w,k⟩ := step l ap
  let H := 2^h
  have hK : H≤K := by
    have q := Nat.le_mul_of_pos_left (2^h) ap
    unfold H;omega
  have hp : 0<H := Nat.two_pow_pos _
  have L : 4*(a*H)≤r := w
  have R : r<8*(a*H) := k
  let T := a*(z+256*H)-m*D
  have pp : a*(z+256*H)=a*z+256*(a*H) := by rw [Nat.mul_add,Nat.mul_left_comm a 256]
  have up : T≤512*(a*H) := by unfold T;omega
  have eq : a*(z+256*H)=T+m*D := by unfold T;omega
  let t := T/(a*H)
  let b := T%(a*H)
  have pos := Nat.mul_pos ap hp
  have small : b<a*H := Nat.mod_lt _ pos
  have tl : t≤512 := Nat.le_of_mul_le_mul_right (Nat.le_trans (Nat.div_mul_le_self _ _) up) pos
  have clean : t*H≤512*H := Nat.mul_le_mul_right _ tl
  have f : mark x y≤z+256*H-t*H := by unfold z center;omega
  have bxy : b*x<a*y := by
    have l := (Nat.le_div_iff_mul_le hx).mp (show r≤y/x by unfold mark at far;omega)
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by omega : b<r) hx)
      (Nat.le_trans l (Nat.le_mul_of_pos_left _ ap))
  refine ⟨a,b,h,t,hK,tl,device (m:=m) hx f bxy (by omega) ?_⟩
  have tr : t*(a*H)+b=T := by rw [Nat.mul_comm t];exact Nat.div_add_mod _ _
  rw [Nat.mul_left_comm t a] at tr
  change a*(z+256*H-t*H)=m*D+b
  rw [Nat.mul_sub]
  omega

theorem level (lo : 4096≤D) (hi : D≤K*K) :
    ∃i, 64≤2^i ∧ 2^i≤K ∧ 2^i*2^i≤D ∧ D<4*(2^i*2^i) := by
  let i := D.log2/2
  have a : 12≤D.log2 := (Nat.le_log2 (by omega)).mpr lo
  have b : 64≤2^i := Nat.pow_le_pow_right (by decide : 0<2) (show 6≤i by unfold i;omega)
  have g : 2^i*2^i≤D := by
    rw [←Nat.pow_add]
    exact (Nat.le_log2 (by omega)).mp (by unfold i;omega)
  have e : 2^i≤K := by
    apply Nat.le_of_not_lt
    intro bad
    exact Nat.not_lt_of_le (Nat.le_trans g hi) (Nat.mul_lt_mul_of_lt_of_lt bad bad)
  refine ⟨i,b,e,g,?_⟩
  rw [show 4=2^2 by decide,←Nat.pow_add,←Nat.pow_add]
  exact Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (by unfold i;omega))

end ILR.Joint.Reinvest
