import ILR.Bounds.PrevisitLeft

namespace ILR.Joint.Previsit
open Free Spectrum
open Bridge (Slot red blue shade_len mstep lcmList list_spec list_pos slots slots_len
  front front_zero front_bound aligned_prefix residual color_step front_step)
open Direct (addR addL scaleR scaleL)
variable {a b c d i j k l n m x y r s t p q z h : Nat} {A B : Row} {L : List Nat}

namespace Rig
variable {F : Rig} {u v : Node}

private def fill {α β : Type} (A : List α) (f : α → Nat) (g : α → Nat → β) :=
  A.flatMap fun p => (List.range (f p)).map (g p)

private theorem fill_mem {α β : Type} {x : β} {A : List α} {f : α → Nat} {g : α → Nat → β} :
    x∈fill A f g ↔ ∃ a∈A, ∃ i<f a, g a i=x := by
  simp [fill,List.mem_flatMap,List.mem_map]

private theorem fill_len {α β : Type} (A : List α) (f : α → Nat) (g : α → Nat → β) :
    (fill A f g).length=(A.map f).sum := by simp [fill,List.length_flatMap]

private theorem fill_nodup {α β : Type} {A : List α} {f : α → Nat} {g : α → Nat → β}
    (nd : A.Nodup) (inj : ∀ a b i j, g a i=g b j → a=b ∧ i=j) :
    (fill A f g).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro a _
    exact List.pairwise_map.mpr (List.Pairwise.imp
      (fun {i j} h e => h (inj a a i j e).2) List.nodup_range)
  apply List.Pairwise.imp _ nd
  intro a b ne u hu v hv eq
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hv
  exact ne (inj _ _ i j eq).1

def chainList (F : Rig) := (List.range F.L).map (fun i => Node.chain (i+1))
def pulses (F : Rig) :=
  fill (fill F.slotsQ id Prod.mk) (fun _ => F.M) (fun p => Node.pulse p.1 p.2)
def bank (A : Row) (c : Nat → Nat → Nat → Node) :=
  fill A (fun p => p.1+p.2) (fun p => c p.1 p.2)
def book (F : Rig) := F.chainList ++ ([Node.R,.B,.dead] ++
  (F.pulses ++ (bank F.A .left ++ bank F.B .right)))

def size (F : Rig) := F.W+F.L+3+(1+F.gates.sum)*F.M

theorem pulse_size (F : Rig) : F.pulses.length=(1+F.gates.sum)*F.M := by
  rw [pulses,fill_len]
  have h (s : List (Nat × Nat)) : (s.map (fun _ => F.M)).sum=s.length*F.M := by
    induction s with
    | nil => simp
    | cons _ s ih => simp [ih,Nat.succ_mul,Nat.add_comm]
  rw [h,fill_len]
  simp [slotsQ]

theorem book_size (F : Rig) : F.book.length=F.size := by
  simp only [book,List.length_append,chainList,List.length_map,List.length_range,pulse_size,
    bank,fill_len,List.length_cons,List.length_nil,size,W,mass]
  omega

def Real (F : Rig) : Node → Prop
  | .chain i => 0<i ∧ i≤F.L
  | .R | .B | .dead => True
  | .pulse q b t => q∈F.slotsQ ∧ b<q ∧ t<F.M
  | .left a b i => (a,b)∈F.A ∧ i<a+b
  | .right c d j => (c,d)∈F.B ∧ j<c+d

private theorem pulse_mem : u∈F.pulses ↔
    ∃ q∈F.slotsQ, ∃ b<q, ∃ t<F.M, Node.pulse q b t=u := by
  rw [pulses,fill_mem]
  constructor
  · rintro ⟨p,w,i,l,z⟩
    obtain ⟨q,h,b,g,rfl⟩ := fill_mem.mp w
    exact ⟨q,h,b,g,i,l,z⟩
  rintro ⟨q,h,b,g,i,l,z⟩
  exact ⟨(q,b),fill_mem.mpr ⟨q,h,b,g,rfl⟩,i,l,z⟩

private theorem bank_mem {c : Nat → Nat → Nat → Node} : u ∈ bank A c ↔
    ∃ a b, (a,b)∈A ∧ ∃ i<a+b, c a b i=u := by
  rw [bank,fill_mem]
  constructor
  · rintro ⟨⟨a,b⟩,w,i,l,z⟩
    exact ⟨a,b,w,i,l,z⟩
  rintro ⟨a,b,w,i,l,z⟩
  exact ⟨(a,b),w,i,l,z⟩

private theorem chain_mem : u∈F.chainList ↔ ∃ i<F.L, Node.chain (i+1)=u := by
  simp [chainList,List.mem_map]

theorem mem : u∈F.book ↔ F.Real u := by
  cases u <;> simp [book,Real,pulse_mem,bank_mem,chain_mem]
  case chain i =>
    constructor
    · rintro ⟨v,a,b⟩;omega
    intro h;exact ⟨i-1,by omega,by omega⟩
  case pulse q b t =>
    constructor
    · rintro ⟨_,h,_,l,_,z,rfl,rfl,rfl⟩;exact ⟨h,l,z⟩
    rintro ⟨h,l,z⟩;exact ⟨q,h,b,l,t,z,rfl,rfl,rfl⟩
  all_goals
    constructor
    · rintro ⟨_,_,h,_,l,rfl,rfl,rfl⟩;exact ⟨h,l⟩
    rintro ⟨h,l⟩;exact ⟨_,_,h,_,l,rfl,rfl,rfl⟩

theorem listQ (F : Rig) : F.slotsQ.Nodup := by
  refine List.nodup_cons.mpr ⟨?_,(List.pairwise_append.mp F.valid.distinct).1⟩
  intro h;have := F.strong _ h;omega

theorem nodup (fa : F.A.Nodup) (fb : F.B.Nodup) : F.book.Nodup := by
  have ha : (bank F.A .left).Nodup := fill_nodup fa (by
    rintro ⟨a,b⟩ ⟨c,d⟩ i j e;cases e;exact ⟨rfl,rfl⟩)
  have hb : (bank F.B .right).Nodup := fill_nodup fb (by
    rintro ⟨a,b⟩ ⟨c,d⟩ i j e;cases e;exact ⟨rfl,rfl⟩)
  have hp : F.pulses.Nodup := fill_nodup
    (fill_nodup F.listQ (by intro q r i j e;cases e;exact ⟨rfl,rfl⟩)) (by
      rintro ⟨q,b⟩ ⟨w,d⟩ i j e;cases e;exact ⟨rfl,rfl⟩)
  have hc : F.chainList.Nodup := List.pairwise_map.mpr
    (List.Pairwise.imp (fun h e => h (Nat.succ.inj (Node.chain.inj e))) List.nodup_range)
  unfold book
  refine List.pairwise_append.mpr ⟨hc,List.pairwise_append.mpr ⟨by decide,
    List.pairwise_append.mpr ⟨hp,List.pairwise_append.mpr ⟨ha,hb,?_⟩,?_⟩,?_⟩,?_⟩
  all_goals
    intro x h y m e
    subst y
    cases x <;> simp [chain_mem,pulse_mem,bank_mem] at h m

theorem addressed (h : u∈F.book) : F.Addressed u := by
  have a := mem.mp h
  cases u with
  | chain i => exact chain_alone a.1 a.2
  | R => exact F.fork_alone.1
  | B => exact F.fork_alone.2.1
  | dead => exact F.fork_alone.2.2
  | pulse q b t => exact clock_alone a.1 a.2.1 a.2.2
  | left u v i => exact left_alone a.1 a.2
  | right u v i => exact right_alone a.1 a.2

theorem Run.mem (s : F.Run t r u) (h : 0<t) : u∈F.book := by
  have g := s.sound
  apply Rig.mem.mpr
  cases u with
  | chain i => obtain ⟨l,rfl,_⟩ := g;exact ⟨h,l⟩
  | R | B | dead => trivial
  | pulse q i j =>
    obtain ⟨z,k,_,_,rfl,rfl⟩ := g
    exact ⟨z,Nat.mod_lt _ (qpos z), Nat.mod_lt _ F.Mpos⟩
  | left a b j =>
    obtain ⟨w,k,_,_,rfl⟩ := g
    exact ⟨w,Nat.mod_lt _ (lpos w)⟩
  | right c d j => exact ⟨g.1,g.2.1⟩

end Rig
end ILR.Joint.Previsit
