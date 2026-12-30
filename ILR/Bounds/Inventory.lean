import ILR.Bounds.Isolation

namespace ILR.Joint.Bridge
open Free
variable {a b c d i j k l n m x y r s t : Nat} {A B : Row}
variable {D : Machine} {u v : Node} {q : Slot} {e : Bool}

def slots (make : Nat → Nat → Nat → Slot) (A : Row) : List Slot :=
  A.flatMap fun u => (List.range (u.1+u.2)).map (make u.1 u.2)

theorem slots_len (make : Nat → Nat → Nat → Slot) (A : Row) :
    (slots make A).length=mass A := by
  induction A with
  | nil => rfl
  | cons p F ih =>
    unfold slots at *
    simp [mass] at ih ⊢

def Machine.pool (D : Machine) := slots .left D.A ++ slots .right D.B

theorem left_mem (ha : (a,b)∈D.A) (hi : i<a+b) : Slot.left a b i ∈ D.pool :=
  List.mem_append.mpr (.inl (List.mem_flatMap.mpr
    ⟨(a,b),ha,List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩⟩))

theorem right_mem (hb : (c,d)∈D.B) (hj : j<d+c) : Slot.right c d j ∈ D.pool :=
  List.mem_append.mpr (.inr (List.mem_flatMap.mpr
    ⟨(c,d),hb,List.mem_map.mpr ⟨j,List.mem_range.mpr (by dsimp;omega),rfl⟩⟩))

theorem Trip.mem (h : Trip D.A D.B i j q) : q∈D.pool := by
  cases h with
  | start e => exact left_mem e (strict_length (D.side.1 _ e)).1
  | step _ g =>
    cases g with
    | left ha hi => exact left_mem ha (Nat.mod_lt _ (by omega))
    | right hb hj => exact right_mem hb hj
    | turn _ hb _ hj _ => exact right_mem hb hj

def chain (make : Nat → Node) (m : Nat) := (List.range m).map (fun t => make (t+1))
def blossom (s : Slot) : List Node :=
  [.loc s,.one s true,.one s false,.two s true,.two s false]

def Machine.book (D : Machine) :=
  chain .hand D.M ++ (chain .shade (2*D.M) ++ (chain .feed (2*D.M-6) ++
  (D.pool.flatMap blossom ++ [.finish,.dead])))

theorem blossom_len (L : List Slot) : (L.flatMap blossom).length = 5*L.length := by
  induction L with
  | nil => rfl
  | cons p L ih => rw [List.flatMap_cons,List.length_append,ih,List.length_cons,
      Nat.mul_succ,Nat.add_comm];rfl

theorem book_size (sp : D.x+D.y≤mass D.A+mass D.B) :
    D.book.length + 4 ≤ 20*(mass D.A+mass D.B) := by
  have b := D.large
  simp only [Machine.book,chain,List.length_append,List.length_map,List.length_range,
    blossom_len,Machine.pool,slots_len,List.length_cons,List.length_nil]
  unfold Machine.M at *
  omega

theorem chain_in (make : Nat → Node) (h : 0<t) (g : t≤m) : make t∈chain make m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t≠0 by omega)
  exact List.mem_map.mpr ⟨k,List.mem_range.mpr (by omega),rfl⟩

theorem Run.mem (h : Run D i j u) (nz : u≠.source) : u∈D.book := by
  have f := h.sound
  simp only [Machine.book,List.mem_append]
  cases u with
  | source => contradiction
  | hand => exact .inl (chain_in _ f.1 f.2.1)
  | shade => exact .inr (.inl (chain_in _ f.1 f.2.1))
  | feed => exact .inr (.inr (.inl (chain_in _ f.1 f.2.1)))
  | finish | dead => simp
  | loc s | one s _ | two s _ =>
    obtain ⟨_,_,w,_,_⟩ := f
    refine .inr (.inr (.inr (.inl (List.mem_flatMap.mpr ⟨s,Trip.mem (D:=D) w,?_⟩))))
    all_goals first | exact List.mem_cons_self | rename_i e;cases e <;> simp [blossom]

end ILR.Joint.Bridge
