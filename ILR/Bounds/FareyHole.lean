import ILR.Bounds.FareyWord
/-! A prime divisor of a near determinant has a missing projection,
uniformly over all labels assigned to this right cycle. The proof
actually works for the indicated divisors without primality. -/
namespace ILR.Joint.Previsit.Reset
open Free Spectrum
variable {a b c d i j k l n m x y r s t p q z h f g B Y K U V X : Nat}


theorem balance (pd : 0<d) (prim : c.gcd d=1) (small : z<d)
    (e : x*d+z*c=y*d+t*c) : ∃ h, t=z+h*d ∧ x=y+h*c := by
  have w : (d:Int) ∣ (c:Int)*((t:Int)-z) := by
    rw [Int.mul_sub, Int.mul_comm (c:Int) t, Int.mul_comm (c:Int),
      ←Int.ofNat_mul,←Int.ofNat_mul]
    rw [show (↑(t*c):Int)-↑(z*c)=↑(x*d)-↑(y*d) by omega]
    exact Int.dvd_sub (Int.ofNat_dvd.mpr (Nat.dvd_mul_left _ _))
      (Int.ofNat_dvd.mpr (Nat.dvd_mul_left _ _))
  have k := Int.natAbs_dvd_natAbs.mpr w
  rw [Int.natAbs_mul,Int.natAbs_ofNat,Int.natAbs_ofNat] at k
  rw [Nat.gcd_comm] at prim
  have v := Kink.cancel prim k
  have tz : z≤t := by
    apply Nat.le_of_not_lt
    intro n
    have := Nat.le_of_dvd (by omega) v
    omega
  obtain ⟨h,he⟩ := v
  rw [Nat.mul_comm d h] at he
  have a : t=z+h*d := by omega
  refine ⟨h,a,Nat.eq_of_mul_eq_mul_right pd ?_⟩
  rw [a,Nat.add_mul z,Nat.mul_assoc h,Nat.mul_comm d c,←Nat.mul_assoc h] at e
  rw [Nat.add_mul];omega

structure Near (a b c d m p B : Nat) : Prop where
  factor : a*d=b*c+m*p
  divisor : 0<m
  small : m≤B
  positive : 0<p
  left : B<a
  blue : 0<b
  primitive : c.gcd d=1
  room : 4*(B*B)<d
  gain : 8*((c+d)*b*B)<p*d

theorem Near.shrink (ok : Near a b c d m p B)
    (size : l*p<2*(c+d)) : 4*(B*(l*b))<d := by
  have q := Nat.mul_le_mul_right (b*B) (Nat.le_of_lt size)
  apply Nat.lt_of_mul_lt_mul_right (a:=p)
  have e : 4*(B*(l*b))*p=4*(l*p*(b*B)) := by
    simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  rw [e,Nat.mul_comm d p]
  have h : 4*(2*(c+d)*(b*B))=8*((c+d)*b*B) := by
    rw [Nat.mul_assoc 2, ←Nat.mul_assoc 4,←Nat.mul_assoc (c+d)]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4 q) (by rw [h];exact ok.gain)

theorem Near.open_slot (ok : Near a b c d m p B) (j : Nat) (cap : j≤c+d) :
    ¬ (p:Int) ∣ (d:Int)-det (pen c d B j) (j-pen c d B j) c d := by
  intro bad
  let X := pen c d B j
  let t := j-X
  have e : X=pen c d B j := rfl
  have tl : t=j-X := rfl
  have pd : 0<d := Nat.lt_of_le_of_lt (Nat.zero_le _) ok.room
  have v : 0<c+d := by omega
  have td : t≤d := by have := (drawn c d B j).1;unfold t X;omega
  have xc : X≤c := pen_cap pd cap
  change (p:Int) ∣ (d:Int)-det X t c d at bad
  rw [det, ←Int.ofNat_mul, ←Int.ofNat_mul] at bad
  have dv := Int.natAbs_dvd_natAbs.mpr bad
  rw [Int.natAbs_ofNat] at dv
  obtain ⟨l,hl⟩ := dv
  rw [Nat.mul_comm p l] at hl
  have low := neg_band v e tl
  have high := pos_band v pd e tl cap
  have small : l*p<2*(c+d) := by omega
  have q := ok.shrink small
  have bp := ok.divisor
  have mb := ok.small
  have z := Nat.le_mul_of_pos_left (l*b) (show 0<B by omega)
  have ge : l*a*d=l*b*c+m*(l*p) := by
    rw [Nat.mul_assoc l a,ok.factor,Nat.mul_add,Nat.mul_assoc l b,Nat.mul_left_comm l m p]
  by_cases pos : t*c+d≤X*d
  · have he : X*d=t*c+d+l*p := by omega
    have eq : m*X*d+l*b*c=(m+l*a)*d+m*t*c := by
      rw [Nat.mul_assoc m X,he,Nat.mul_add,Nat.mul_add m (t*c),Nat.add_mul m,
        Nat.mul_assoc m t];omega
    obtain ⟨h,ht,hx⟩ := balance pd ok.primitive (show l*b<d by omega) eq
    have right := ok.blue
    by_cases zero : l=0
    · rw [zero,Nat.zero_mul,Nat.zero_add] at ht
      rw [zero,Nat.zero_mul,Nat.add_zero] at he
      have o : d ∣ c*t := by
        rw [Nat.mul_comm]
        exact (Nat.dvd_add_iff_left (Nat.dvd_refl d)).mpr (by rw [←he];exact Nat.dvd_mul_left _ _)
      have pr := ok.primitive
      rw [Nat.gcd_comm] at pr
      have div := Kink.cancel pr o
      by_cases r : t=0
      · have fr := pen_axis ok.room e (by omega)
        rw [fr,Nat.zero_mul] at he;omega
      have := Nat.le_of_dvd (by omega) div
      rw [show t=d by omega,Nat.mul_comm d c] at he
      have := Nat.mul_le_mul_right d xc
      omega
    have ll : 0<l := by omega
    have lb := Nat.mul_pos ll right
    have hm := Nat.mul_le_mul_left m td
    have hh : h≤m := Nat.le_of_mul_le_mul_right (by omega) pd
    have g : Below B d t h m :=
      ⟨bp,mb,hh,by omega,by rw [show m*t-h*d=l*b by omega];exact q⟩
    have t0 : t<d := by
      apply Nat.lt_of_not_le
      intro tle
      have u := Nat.mul_le_mul xc tle
      rw [Nat.mul_comm c t] at u;omega
    have st := Nat.mul_pos ll ok.positive
    have m0 := low_pen ok.room e tl t0 g (by omega)
    have := Nat.le_mul_of_pos_left a ll
    have := ok.left
    omega
  have he : X*d+l*p=t*c+d := by omega
  have eq : (m*X+l*a)*d+0*c=m*d+(m*t+l*b)*c := by
    rw [Nat.add_mul,Nat.add_mul (m*t),Nat.zero_mul,Nat.mul_assoc m X,Nat.mul_assoc m t]
    have e1 := congrArg (fun w => m*w) he
    dsimp only at e1
    rw [Nat.mul_add,Nat.mul_add] at e1
    omega
  obtain ⟨h,ht,hx⟩ := balance pd ok.primitive pd eq
  rw [Nat.zero_add] at ht
  have ll : 0<l := by
    by_cases d1 : l=0
    · rw [d1,Nat.zero_mul] at he;omega
    omega
  have lb := Nat.mul_pos ll ok.blue
  have hm := Nat.mul_le_mul_left m td
  have hh : h≤m := by
    apply Nat.le_of_not_lt
    intro more
    have u := Nat.mul_le_mul_right d more
    rw [Nat.succ_mul] at u;omega
  have g : Above B d t h m :=
    ⟨bp,mb,hh,by omega,by rw [show h*d-m*t=l*b by omega];exact q⟩
  have t0 : 0<t := by
    by_cases z : t=0
    · rw [z,Nat.mul_zero,Nat.zero_add] at ht
      by_cases k : h=0
      · rw [k,Nat.zero_mul] at ht;omega
      have := Nat.le_mul_of_pos_left d (show 0<h by omega)
      omega
    omega
  have st := Nat.mul_pos ll ok.positive
  have up := (drawn c d B j).2.2 t t0 (Nat.le_refl t) h m g
  change d+t*c≤X*d ∨ h*c≤m*X at up
  have := Nat.le_mul_of_pos_left a ll
  have := ok.left
  omega

end ILR.Joint.Previsit.Reset
