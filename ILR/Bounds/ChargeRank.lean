import ILR.Bounds.HingeGraph
/-! A shortest red return has a witness for every smaller distance.
No two such witnesses can lie in one all-blue circuit. -/
namespace ILR.Joint.Charge
open Free Reinvest Fusion
variable {a b c d i j k l m n p q r s t x y z h K Q D R L P : Nat}
  {U V U' V' X Y Z : List Nat} {A B C E M A' B' M' : Row} {G : Graph n} {u v w : Fin n} {S S' T : List (Fin n)}
open Bridge (square cube cut_floor cut_pos absolute absolute_bound largeRow big_cost row_charge)
open Kink.Thin (x_pos y_pos axis)
open Direct (bits mulbits powUp changePow doublePow)



def MinRed (G : Graph n) (u v : Fin n) (a : Nat) :=
  (∃b, Walk G (single u) a b v) ∧
  ∀i j, Walk G (single u) i j v → a≤i

theorem redEdge (h : Walk G (single u) a b v) (l : 0<a) (g : Path G v u) :
    ∃p q, Same G u q ∧ G.red p q=true ∧ Path G q p := by
  induction h with
  | start => omega
  | @red i j p q f e _ =>
    exact ⟨p,q,⟨⟨_,_,.red f e⟩,g⟩,e,g.trans ⟨_,_,f⟩⟩
  | @blue i j p q f e ih =>
    exact ih l ((show Path G p q from ⟨_,_,.blue (self _ _) e⟩).trans g)

theorem reduce (g : Walk G (single u) a b v) :
    ∃ i j L, Trace G u i j v L ∧ L.Nodup ∧ i≤a := by
  induction g with
  | @start w hw =>
    have : w=u := by simpa [single] using hw
    subst w
    exact ⟨_,_,_,.start,by simp,by omega⟩
  | @red _ _ _ w _ e ih =>
    obtain ⟨_,_,L,tr,nd,le⟩ := ih
    by_cases m : w∈L
    · obtain ⟨_,_,_,_,_,t,h,_,_,l,_⟩ := tr.cut nd m
      exact ⟨_,_,_,t,h,by omega⟩
    exact ⟨_,_,_,tr.step (.red e),List.nodup_cons.mpr ⟨m,nd⟩,by omega⟩
  | @blue _ _ _ w _ e ih =>
    obtain ⟨_,_,L,tr,nd,le⟩ := ih
    by_cases m : w∈L
    · obtain ⟨_,_,_,_,_,t,h,_,_,l,_⟩ := tr.cut nd m
      exact ⟨_,_,_,t,h,by omega⟩
    exact ⟨_,_,_,tr.step (.blue e),List.nodup_cons.mpr ⟨m,nd⟩,by omega⟩

theorem layers (g : Walk G (single u) a b v)
    (lo : ∀i j, Walk G (single u) i j v → a≤i) (ret : Path G v u) :
    ∀k,k≤a → ∃z, Same G u z ∧ MinRed G u z k := by
  induction g with
  | @start v e =>
    intro k hm
    have : k=0 := by omega
    subst k
    exact ⟨u, .refl _ _,⟨_,self _ _⟩, by intros;omega⟩
  | @red i j p q f e ih =>
    intro k hm
    by_cases x : k=i+1
    · subst k;exact ⟨q,⟨⟨_,_,.red f e⟩,ret⟩,⟨_,.red f e⟩,lo⟩
    exact ih (fun _ _ h => Nat.le_of_succ_le_succ (lo _ _ (.red h e)))
      ((show Path G p q from ⟨_,_,.red (self _ _) e⟩).trans ret) _ (by omega)
  | @blue i j p q f e ih =>
    exact ih (fun _ _ h => lo _ _ (.blue h e))
      ((show Path G p q from ⟨_,_,.blue (self _ _) e⟩).trans ret)

def Ranks (G : Graph n) (u : Fin n) (S : List (Fin n)) (X : List Nat) :=
  X.Nodup ∧ ∀k∈X,∃z∈S, MinRed G u z k

theorem first (eq : ∀z,z∈S ↔ Same G w z) (hu : u∈S) (cy : Circuit G u a b) (red : 0<a) :
    ∃p∈S,∃i j,Circuit G p i j ∧ 0<i ∧ Ranks G p S (List.range i) := by
  obtain ⟨p,q,e,f,i,j,h⟩ := redEdge cy.walk red (.refl _ _)
  obtain ⟨k,⟨l,g⟩,m⟩ := least_exists (F:=fun r => ∃s, Walk G (single q) r s p) i ⟨j,h⟩
  obtain ⟨a,b,L,tr,nd,le⟩ := reduce g
  have fm : Same G w q := ((eq _).mp hu).trans e
  have ret : Path G p q := ⟨_,_,.red (self _ _) f⟩
  refine ⟨q,(eq _).mpr fm,a+1,b,⟨a,b,1,0,p,L,tr,nd,.red f,rfl,rfl⟩,by omega,
    List.nodup_range,?_⟩
  intro r hr
  have := List.mem_range.mp hr
  obtain ⟨z,zq,t⟩ := layers g (fun _ j h => m _ ⟨j,h⟩) ret r (by omega)
  exact ⟨z,(eq _).mpr (fm.trans zq),t⟩

theorem tied (f : Round G v 0 b T) (l : w∈T) (m : u∈T)
    {o : Fin n} (p : MinRed G o w a) (q : MinRed G o u c) : a=c := by
  obtain ⟨a₁,b₁,a₂,b₂,h,i,e,_⟩ := f.visit l
  obtain ⟨c₁,d₁,c₂,d₂,r,s,t,_⟩ := f.visit m
  obtain ⟨u,hg⟩ := p.1
  obtain ⟨v,sg⟩ := q.1
  have := q.2 _ _ (join (join hg i) r)
  have := p.2 _ _ (join (join sg s) h)
  omega

theorem ranks_le (g : Ranks G u S X) : X.length≤S.length := by
  induction X generalizing S with
  | nil => simp
  | cons k X ih =>
    obtain ⟨nd,e⟩ := g
    obtain ⟨nm,dup⟩ := List.nodup_cons.mp nd
    obtain ⟨v,hv,c⟩ := e _ List.mem_cons_self
    have f : Ranks G u (S.erase v) X := by
      refine ⟨dup,?_⟩
      intro j hj
      obtain ⟨w,hw,l⟩ := e _ (List.mem_cons_of_mem _ hj)
      have ne : w≠v := by
        intro r;subst w
        obtain ⟨_,m⟩ := c.1
        obtain ⟨_,n⟩ := l.1
        have h := l.2 _ _ m
        have h' := c.2 _ _ n
        exact nm (show j=k by omega ▸ hj)
      exact ⟨w,(List.mem_erase_of_ne ne).mpr hw,l⟩
    have b := ih f
    rw [List.length_erase_of_mem hv] at b
    have := List.length_pos_of_mem hv
    rw [List.length_cons];omega

end ILR.Joint.Charge
