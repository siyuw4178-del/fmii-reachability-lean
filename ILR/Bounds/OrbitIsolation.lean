import ILR.Bounds.OrbitRuns

namespace ILR.Joint.Direct
open Free Spectrum
open Bridge (Slot red blue shade_len front front_zero color_step mstep lcmList list_spec list_pos aligned_prefix slots slots_len)
variable {a b c d i j k l n m x y r s t p z Y : Nat} {A B : Row} {L : List Nat}
variable {F : Rig} {u v : Node} {q : Slot} {e : Bool}

def Alone (F : Rig) (i j : Nat) (u : Node) :=
  Run F i j u ∧ ∀ v, Run F i j v → v=u

theorem hand_unique (F : Rig) (ht : 0<t) (bnd : t<F.M) :
    Alone F (F.R 0 t) (F.S 0 t) (.hand t) := by
  refine ⟨hand_run F 0 ht (by omega),?_⟩
  intro v f
  have h := f.sound
  have x := F.pos
  have y := F.pos'
  have eq : F.R 0 t + F.S 0 t = t := by simp [F.length]
  have pos : 0<F.R 0 t := by simp [Rig.R];omega
  have b : F.S 0 t < F.y := by unfold Rig.M at bnd;simp [Rig.S];omega
  have low : F.M=F.x+F.y := rfl
  clear f
  cases v with
  | source => simp only [Match] at h;omega
  | hand l =>
    obtain ⟨g,z,p,w,d⟩ := h
    rw [w,d,F.length] at eq
    by_cases hp : p=0
    · subst p;simp at eq;rw [eq]
    have k : F.M ≤ F.M*p := Nat.le_mul_of_pos_right _ (by omega)
    omega
  | shade l => simp only [Match,Rig.maskRed] at h;omega
  | feed l => simp only [Match,Rig.feedRed] at h;omega
  | loc => obtain ⟨_,_,_,_,_⟩ := h;omega
  | prism => obtain ⟨_,_,_,_,_,_,_,_⟩ := h;omega
  | dead =>
    obtain ⟨p,_,_,w,d⟩ := h
    rw [w,d,F.length] at eq;omega

theorem lap_unique (ht : 0<t) (bnd : t≤n) (e : n*k+n=n*p+t) : p=k ∧ t=n := by
  by_cases u : p<k
  · have l := Nat.mul_le_mul_left n u
    rw [Nat.mul_succ] at l;omega
  by_cases v : k<p
  · have l := Nat.mul_le_mul_left n v
    rw [Nat.mul_succ] at l;omega
  rw [show p=k by omega] at e;omega

def Rig.wait (F : Rig) := Nat.lcm F.P F.Q
def Rig.size (F : Rig) := F.M*(F.wait+1)

theorem Rig.wait_pos (F : Rig) : 0<F.wait := Nat.pos_of_ne_zero (Nat.lcm_ne_zero
  (Nat.ne_of_gt F.Ppos) (Nat.ne_of_gt (period_pos _)))

theorem Rig.size_pos (F : Rig) : 0<F.size := Nat.mul_pos (by have := F.large;omega) (by omega)

theorem only_hand (hk : 0<k) (dvd : F.wait∣k)
    (f : Run F (F.R k F.M) (F.S k F.M) u) : u=.hand F.M := by
  have h := f.sound
  have len := F.length k F.M
  have large := F.large
  have late : F.M < F.R k F.M+F.S k F.M := by
    rw [len]
    have : F.M ≤ F.M*k := Nat.le_mul_of_pos_right _ hk
    omega
  have hq := Nat.dvd_trans (Nat.dvd_lcm_right F.P F.Q) dvd
  have hp := Nat.dvd_trans (Nat.dvd_lcm_left F.P F.Q) dvd
  have x := F.pos
  have fm : F.M=F.x+F.y := rfl
  clear f
  cases u with
  | source | feed => simp only [Match] at h;omega
  | shade => simp only [Match] at h;omega
  | hand t =>
    obtain ⟨ht,z,p,o,q⟩ := h
    rw [o,q,F.length] at len
    rw [(lap_unique ht z len.symm).2]
  | loc s =>
    obtain ⟨i,j,w,r,s'⟩ := h
    obtain ⟨hr,hb⟩ := F.end_col k
    rw [show i=F.x*k by omega,show j=F.y*k by omega] at w
    exact False.elim (w.miss hk hp)
  | prism z l t =>
    obtain ⟨_,_,ht,b,p,_,r,s⟩ := h
    have eq : F.M*k+F.M=F.M*(p+1)+t := by
      rw [Nat.mul_succ]
      have := F.length p t;omega
    obtain ⟨rfl,rfl⟩ := lap_unique ht b eq
    rw [(F.end_col _).1,(F.end_col _).1,Nat.mul_succ] at r
    omega
  | dead =>
    obtain ⟨p,_,bad,o,q⟩ := h
    rw [o,q,F.length] at len
    have e : p=k := (lap_unique (by omega : 0<F.M) (Nat.le_refl _) len.symm).1
    exact False.elim (bad (e ▸ hq))

theorem isolation (F : Rig) (k : Nat) :
    Alone F (F.R k F.M) (F.S k F.M) (.hand F.M) ↔ 0<k ∧ F.wait∣k := by
  have big := F.large
  constructor
  · intro h
    have hk : 0<k := by
      by_cases e : k=0
      · subst k
        obtain ⟨a,b,g⟩ := F.live
        have w := enter_run (F:=F) g
        obtain ⟨r,s⟩ := F.end_col 0
        simp only [Nat.mul_zero,Nat.zero_add] at r s
        rw [r,s] at h
        cases h.2 _ w
      omega
    have q : F.Q∣k := Classical.byContradiction fun m => by cases h.2 _ (dead_run F m)
    have cost : F.W*F.W ≤ k := Nat.le_trans F.cover (Nat.le_of_dvd hk q)
    refine ⟨hk,Nat.lcm_dvd (Classical.byContradiction fun bad => ?_) q⟩
    obtain ⟨u,v⟩ := pass_of_not_dvd F cost bad
    obtain ⟨r,s⟩ := F.end_col k
    rw [r,s,Nat.add_comm (F.x*k),Nat.add_comm (F.y*k)] at h
    cases h.2 _ v.expand
  rintro ⟨hk,dvd⟩
  exact ⟨hand_run F _ (by omega) (Nat.le_refl _),fun _ f => only_hand hk dvd f⟩

theorem first (h : Alone F i j (.hand F.M)) : F.size ≤ i+j := by
  obtain ⟨_,_,p,rfl,rfl⟩ := h.1.sound
  obtain ⟨hp,hd⟩ := (isolation F p).mp h
  rw [F.length, ← Nat.mul_succ]
  exact Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.le_of_dvd hp hd))

end ILR.Joint.Direct
