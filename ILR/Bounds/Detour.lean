import ILR.Bounds.FreeRoute
import ILR.Bounds.Assist

namespace ILR.Joint.Free
variable {n t P D x y i j a b c d e f g h r s : Nat}
  {G : Graph n} {u v w z : Fin n} {S : List (Fin n)}

/-- Shorten a connector, without imposing any colour requirement. -/
theorem simple (h : Path G u v) :
    ∃ i j L, Trace G u i j v L ∧ L.Nodup := by
  obtain ⟨p,q,g⟩ := h
  induction g with
  | @start w hw =>
    have : w=u := by simpa [single] using hw
    subst w
    exact ⟨_,_,_,.start,by simp⟩
  | @red _ _ _ w _ e ih =>
    obtain ⟨_,_,L,tr,nd⟩ := ih
    by_cases m : w∈L
    · obtain ⟨_,_,_,_,_,t,h,_⟩ := tr.cut nd m
      exact ⟨_,_,_,t,h⟩
    exact ⟨_,_,_,tr.step (.red e),List.nodup_cons.mpr ⟨m,nd⟩⟩
  | @blue _ _ _ w _ e ih =>
    obtain ⟨_,_,L,tr,nd⟩ := ih
    by_cases m : w∈L
    · obtain ⟨_,_,_,_,_,t,h,_⟩ := tr.cut nd m
      exact ⟨_,_,_,t,h⟩
    exact ⟨_,_,_,tr.step (.blue e),List.nodup_cons.mpr ⟨m,nd⟩⟩

def Same (G : Graph n) (u v : Fin n) := Path G u v ∧ Path G v u

theorem connector (sc : SCCBound G t) (h : Same G u v) :
    ∃ i j, i+j+1 ≤ t ∧ Walk G (single u) i j v := by
  obtain ⟨i,j,L,tr,nd⟩ := simple h.1
  refine ⟨i,j,tr.local_length nd sc ?_,tr.walk⟩
  intro z hz
  obtain ⟨_,_,_,_,_,_,_,_,_,b,_⟩ := tr.both nd hz
  exact Path.trans ⟨_,_,b.walk⟩ h.2

theorem repeatWalk (f : Walk G (single u) i j u) (k : Nat) :
    Walk G (single u) (i*k) (j*k) u := by
  induction k with
  | zero => simp;exact self _ _
  | succ k ih => rw [Nat.mul_succ,Nat.mul_succ];exact join ih f

/-- A remote circuit in the same SCC as an on-route anchor. -/
def Access (G : Graph n) (u v : Fin n) (a b : Nat) :=
  ∃ w, (Same G u w ∨ Same G v w) ∧ Circuit G w a b

theorem Access.size (h : Access G u v a b) (sc : SCCBound G t) : a+b ≤ t := by
  obtain ⟨_,_,cyc⟩ := h
  exact (cyc.size sc).2

/-- For each remote circuit, the connector contributes ∆ copies of one
    bounded vector. Its contribution vanishes mod ∆ in both coordinates. -/
theorem Access.detour (h : Access G u v a b) (sc : SCCBound G t)
    (hu : u ∈ S) (hv : v ∈ S) (hd : 0 < D) :
    ∃ i j, i+j ≤ 2*t ∧ ∀ k, ReturnAt G S (a*k+i*D) (b*k+j*D) := by
  obtain ⟨z,same,cyc⟩ := h
  obtain ⟨w,mem,hi⟩ : ∃ w ∈ S, Same G w z := same.elim
    (fun h => ⟨u,hu,h⟩) (fun h => ⟨v,hv,h⟩)
  obtain ⟨i,j,le,f⟩ := connector sc hi
  obtain ⟨x,y,len,g⟩ := connector sc (show Same G z w from ⟨hi.2,hi.1⟩)
  refine ⟨i+x,j+y,by omega,fun k => ⟨w,mem,?_⟩⟩
  have e := join (join (join f (repeatWalk cyc.walk k)) g) (repeatWalk (join f g) (D-1))
  rw [show (i+x)*D=(i+x)*(D-1)+(i+x) by rw [← Nat.mul_succ];congr;omega,
    show (j+y)*D=(j+y)*(D-1)+(j+y) by rw [← Nat.mul_succ];congr;omega]
  rw [show a*k+((i+x)*(D-1)+(i+x))=i+a*k+x+(i+x)*(D-1) by omega,
    show b*k+((j+y)*(D-1)+(j+y))=j+b*k+y+(j+y)*(D-1) by omega]
  exact e

end ILR.Joint.Free
