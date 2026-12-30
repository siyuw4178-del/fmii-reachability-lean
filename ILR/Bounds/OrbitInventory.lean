import ILR.Bounds.OrbitIsolation

namespace ILR.Joint.Direct
open Free Spectrum
open Bridge (Slot red blue shade_len front front_zero color_step mstep lcmList list_spec list_pos aligned_prefix slots slots_len)
variable {a b c d i j k l n m x y r s t p z Y : Nat} {A B : Row} {L : List Nat}
variable {F : Rig} {u v : Node} {q : Slot} {e : Bool}

def Rig.pool (F : Rig) := slots .left F.A ++ slots .right F.B

theorem left_mem (ha : (a,b)∈F.A) (hi : i<a+b) : Slot.left a b i ∈ F.pool :=
  List.mem_append.mpr (.inl (List.mem_flatMap.mpr
    ⟨(a,b),ha,List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩⟩))

theorem right_mem (hb : (c,d)∈F.B) (hj : j<d+c) : Slot.right c d j ∈ F.pool :=
  List.mem_append.mpr (.inr (List.mem_flatMap.mpr
    ⟨(c,d),hb,List.mem_map.mpr ⟨j,List.mem_range.mpr (by dsimp;omega),rfl⟩⟩))

theorem Pass.mem (h : Pass F i j q) : q∈F.pool := by
  cases h with
  | start e => exact left_mem e (strict_length (F.side.1 _ e)).1
  | step _ g =>
    cases g with
    | left ha hi => exact left_mem ha (Nat.mod_lt _ (by omega))
    | right hb hj => exact right_mem hb hj
    | jump _ hb _ hj _ _ _ => exact right_mem hb hj

def chain (make : Nat → Node) (m : Nat) := (List.range m).map (fun t => make (t+1))

theorem flat_size {α β : Type} (Z : List α) (f : α → List β)
    (h : ∀ i, (f i).length=m) : (Z.flatMap f).length=Z.length*m := by
  induction Z with
  | nil => simp
  | cons z L ih =>
    rw [List.flatMap_cons,List.length_append,h,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

def row (F : Rig) (z : Nat) := (List.range F.k).flatMap fun l => chain (.prism z l) F.M
def masks (F : Rig) := (List.range F.k).flatMap fun z => row F (z+1)
def Rig.book (F : Rig) :=
  chain .hand F.M ++ (chain .shade F.M ++ (chain .feed (F.M-1) ++
  (F.pool.map Node.loc ++ (masks F ++ [.dead]))))

theorem row_size (F : Rig) (z : Nat) : (row F z).length=F.k*F.M := by
  unfold row
  rw [flat_size _ _ (m:=F.M) (by simp [chain]),List.length_range]

theorem masks_size (F : Rig) : (masks F).length=F.k*(F.k*F.M) := by
  unfold masks
  rw [flat_size _ _ (m:=F.k*F.M) (by simp [row_size]),List.length_range]

theorem book_size (F : Rig) : F.book.length = F.W+(F.k*F.k+3)*F.M := by
  have := F.large
  simp only [Rig.book,chain,List.length_append,List.length_map,List.length_range,
    Rig.pool,slots_len,List.length_cons,List.length_nil,masks_size,Rig.W]
  rw [Nat.add_mul,Nat.mul_assoc]
  omega

theorem chain_in (make : Nat → Node) (h : 0<t) (g : t≤m) : make t∈chain make m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t≠0 by omega)
  exact List.mem_map.mpr ⟨k,List.mem_range.mpr (by omega),rfl⟩


theorem Run.mem (h : Run F i j u) (nz : u≠.source) : u∈F.book := by
  have f := h.sound
  simp only [Rig.book,List.mem_append]
  cases u with
  | source => contradiction
  | hand => exact .inl (chain_in _ f.1 f.2.1)
  | shade => exact .inr (.inl (chain_in _ f.1 f.2.1))
  | feed => exact .inr (.inr (.inl (chain_in _ f.1 (by have := f.2.1;omega))))
  | dead => simp
  | loc s =>
    obtain ⟨_,_,w,_,_⟩ := f
    exact .inr (.inr (.inr (.inl (List.mem_map.mpr ⟨s,w.mem,rfl⟩))))
  | prism z l t =>
    obtain ⟨hp,ub,ht,bt,p,rfl,_,_⟩ := f
    obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
    have := Nat.mod_lt p hp
    refine .inr (.inr (.inr (.inr (.inl (List.mem_flatMap.mpr
      ⟨q,List.mem_range.mpr (by omega),?_⟩)))))
    exact List.mem_flatMap.mpr ⟨_,List.mem_range.mpr (Nat.lt_of_lt_of_le (Nat.mod_lt _ hp) ub),chain_in _ ht bt⟩

end ILR.Joint.Direct
