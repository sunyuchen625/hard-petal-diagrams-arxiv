import BoardTraces

namespace HardPetal.Board
open AmbientTriangle Vertical Warp Set
noncomputable section

/-- Bottom arms from (u,a,0),(v,b,0) meet a common outer column. -/
def arms (u v a b x : ℝ) := flat u x a ∪ flat v x b
def arch (u v a b x : ℝ) := arms u v a b x ∪ cap x a b
def elbow (u v a b x : ℝ) := arms u v a b x ∪ tent x a b

def lead (u v a b p q : ℝ) :=
  arc (u,a,0) (p,a,-1) ∪ arc (v,b,0) (q,b,-1)
def tunnel (u v a b x : ℝ) :=
  lead u v a b x x ∪ arc3 x a b (-1) (-2)

structure Room (A : Set V) (u v a b x : ℝ) : Prop where
  poly : Poly A
  ne : a≠b
  left : u≠x
  right : v≠x
  base : ∀ i j z, (i,j,z)∈A → 0≤z
  free : ∀ j z, (x,j,z)∉A
  low : ∀ i, (i,a,0)∈A → i=u
  high : ∀ i, (i,b,0)∈A → i=v

variable {A : Set V} {u v a b x y i j z w t : ℝ}

def stem (u a x i j z w : ℝ) :=
  z=0 ∧ j=a ∧ ∃ t : ℝ, 0≤t ∧ t≤1 ∧ i=blend t u x ∧ w= -t

def lower (u v a b x i j z w : ℝ) :=
  stem u a x i j z w ∨ stem v b x i j z w ∨
    (i=x ∧ ∃ t : ℝ, 0≤t ∧ t≤3 ∧ j=atStep a b t ∧ z=peak t ∧ w= -1-peak t)

theorem bottom_stem (e : stem u a x i j z w) (k : u≠x) :
    w≤0 ∧ (i=u → w=0) ∧ (i=x → w= -1) := by
  obtain ⟨_,_,r,l,_,rfl,rfl⟩ := e
  exact ⟨neg_nonpos.mpr l,fun f => by rw [uniq_blend (t:=r) (r:=0) k (by simpa only [show blend 0 u x=u by simp [blend]] using f)];ring,
    fun f => by rw [uniq_blend (t:=r) (r:=1) k (by simpa only [show blend 1 u x=x by simp [blend]] using f)]⟩

theorem Room.fixed (p : Room A u v a b x) (m : (i,j,t)∈A)
    (s : lower u v a b x i j z w) :
    z≤t ∧ w≤t ∧ (z=t ↔ w=t) := by
  have h := p.base _ _ _ m
  rcases s with s|s|⟨rfl,_⟩
  · obtain ⟨k,d,_⟩ := bottom_stem s p.left
    rw [s.1]
    refine ⟨h,k.trans h,fun f => (d (p.low _ (by rwa [s.2.1,←f] at m))).trans f,?_⟩
    intro e; linarith
  · obtain ⟨k,d,_⟩ := bottom_stem s p.right
    rw [s.1]
    refine ⟨h,k.trans h,fun f => (d (p.high _ (by rwa [s.2.1,←f] at m))).trans f,?_⟩
    intro e; linarith
  exact (p.free _ _ m).elim

theorem Room.side (p : Room A u v a b x) (e : stem u a x i j z w)
    (f : lower u v a b x i j t y) : z=t ∧ w=y := by
  have d := (bottom_stem e p.left).2.2
  rcases f with f|f|⟨m,r,_,_,g,h,k⟩
  · obtain ⟨rfl,_,r,_,_,rfl,rfl⟩ := e
    obtain ⟨rfl,_,s,_,_,eq,rfl⟩ := f
    exact ⟨rfl,congrArg Neg.neg (uniq_blend p.left eq)⟩
  · exact (p.ne (e.2.1.symm.trans f.2.1)).elim
  · have hr : r=0 := uniq_step p.ne (g.symm.trans (e.2.1.trans (step_zero ..).symm))
    rw [e.1,d m,h,k,hr,peak_left le_rfl zero_le_one,sub_zero]
    exact ⟨rfl,rfl⟩

end
end HardPetal.Board
