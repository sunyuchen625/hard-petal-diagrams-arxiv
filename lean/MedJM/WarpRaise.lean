import WarpLines

namespace HardPetal.Warp
open AmbientTriangle Vertical Set
noncomputable section

/-! A descending edge at x, with endpoints a<b. We move it
around the back of the grid between the two transverse cuts L,R.
Other parts of the curve need only miss the open region over the
edge and meet the top line in its two endpoints. -/
structure Gate where
  x : ℝ
  a : ℝ
  b : ℝ
  L : ℝ
  R : ℝ
  left : L<a
  gap : a+4<b
  right : b<R

namespace Gate
variable (g : Gate) {A : Set V}

def clear (A : Set V) :=
  ∀ y z, (g.x,y,z)∈A → z<1 ∨ z=1 ∧ (y=g.a ∨ y=g.b)

def initial := rail g.x 1 g.a g.b

def arch :=
  arc (g.x,g.a,1) (g.x,g.a+1,3/2) ∪
  arc (g.x,g.a+1,3/2) (g.x,g.a+2,2) ∪
  rail g.x 2 (g.a+2) (g.b-2) ∪
  arc (g.x,g.b-2,2) (g.x,g.b-1,3/2) ∪
  arc (g.x,g.b-1,3/2) (g.x,g.b,1)

def roof :=
  arc (g.x,g.a,1) (g.x,g.L,3/2) ∪
  arc (g.x,g.L,3/2) (g.x,g.L,2) ∪
  rail g.x 2 g.L g.R ∪
  arc (g.x,g.R,2) (g.x,g.R,3/2) ∪
  arc (g.x,g.R,3/2) (g.x,g.b,1)

def bridge (x L R : ℝ) :=
  arc (x,L,1) (x,L,2) ∪ rail x 2 L R ∪ arc (x,R,2) (x,R,1)

def finish :=
  rail g.x 1 g.a g.L ∪ bridge g.x g.L g.R ∪ rail g.x 1 g.R g.b

def raised (x y z h : ℝ) :=
  (z=h ∧ (x≠g.x ∨ z<1 ∨ z=1 ∧ (y=g.a ∨ y=g.b))) ∨
  (x=g.x ∧ z=1 ∧ 1≤h ∧
   (y≤g.a+2 ∧ 2*h=2+y-g.a ∨
    g.a+2≤y ∧ y≤g.b-2 ∧ h=2 ∨
    g.b-2≤y ∧ 2*h=2+g.b-y))

theorem raise_safe : Safe g.raised := by
  intro x y u v w z h k
  have := g.gap
  unfold raised at h k
  grind

set_option maxHeartbeats 800000 in
theorem raise (p : Poly A) (c : g.clear A) :
    Iso (A∪g.initial) (A∪g.arch) := by
  have := g.gap
  suffices Wires .Z g.raised (A∪g.initial) (A∪g.arch) from this.iso g.raise_safe
  apply Wires.join
  · apply p.fixed
    intro x y z m
    exact .inl ⟨rfl,or_iff_not_imp_left.mpr fun h => c y z (by
      rw [not_not.mp h] at m
      exact m)⟩
  unfold initial arch
  rw [divide _ _ (b:=g.b-1) (by linarith) (by linarith),
      divide _ _ (b:=g.b-2) (by linarith) (by linarith),
      divide _ _ (b:=g.a+2) (by linarith) (by linarith),
      divide _ _ (b:=g.a+1) (by linarith) (by linarith)]
  repeat' apply Wires.join
  all_goals
    apply Wires.Z
    intro r l h
    refine .inr ⟨stay ..,stay ..,?_,?_⟩
  all_goals unfold blend
  · linarith
  · left; constructor <;> linarith
  · linarith
  · left; constructor <;> linarith
  · linarith
  · right; left
    have t : g.a+2≤g.b-2 := by linarith
    exact ⟨lo t l,hi t h,stay ..⟩
  · linarith
  · right; right; constructor <;> linarith
  · linarith
  · right; right; constructor <;> linarith
end Gate

end
end HardPetal.Warp
