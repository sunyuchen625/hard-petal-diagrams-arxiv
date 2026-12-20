import WarpRaise

namespace HardPetal.Warp
open AmbientTriangle Vertical Set
noncomputable section

namespace Gate
variable (g : Gate) {A : Set V}

def ramp (z : ℝ) := min (2*(z-1)) 1

def spread (x z y f : ℝ) :=
  ((x≠g.x ∨ z<1) ∧ y=f) ∨ (x=g.x ∧ 1≤z ∧
   (z<2 ∧ (y=g.a+2*(z-1) ∧ f=blend (ramp z) g.a g.L ∧ f≤g.a ∨
           y=g.b-2*(z-1) ∧ f=blend (ramp z) g.b g.R ∧ g.b≤f) ∨
    z=2 ∧ ∃ r : ℝ, y=blend r (g.a+2) (g.b-2) ∧ f=blend r g.L g.R))

theorem top_order {a b l m t s : ℝ} (u : a<b) (v : l<m) :
    (blend t a b≤blend s a b → blend t l m≤blend s l m) ∧
    (blend t a b<blend s a b → blend t l m<blend s l m) := by
  rcases lt_trichotomy t s with h|h|h
  · exact ⟨fun _ => (dif v h).le,fun _ => dif v h⟩
  · simp [h]
  · exact ⟨fun e => ((dif u h).not_ge e).elim,fun e => ((dif u h).not_ge e.le).elim⟩

theorem spread_safe : Safe g.spread := by
  intro x z u v w t h k
  have := g.gap
  by_cases m : x=g.x ∧ z=2
  · obtain ⟨rfl,rfl⟩ := m
    simp only [spread,ne_eq,not_true_eq_false,false_or] at h k
    obtain ⟨s,rfl,rfl⟩ : ∃ s, u=blend s (g.a+2) (g.b-2) ∧ v=blend s g.L g.R := by
      rcases h with a|⟨_,_,b|c⟩
      · linarith [a.1]
      · linarith [b.1]
      · exact c.2
    obtain ⟨r,rfl,rfl⟩ : ∃ r, w=blend r (g.a+2) (g.b-2) ∧ t=blend r g.L g.R := by
      rcases k with a|⟨_,_,b|c⟩
      · linarith [a.1]
      · linarith [b.1]
      · exact c.2
    exact top_order (by linarith) (by linarith [g.left,g.right])
  · unfold spread at h k
    grind

theorem atCut (y : ℝ) (e : y=g.a ∨ y=g.b) : g.spread g.x 1 y y := by
  refine .inr ⟨rfl,le_rfl,.inl ⟨by norm_num,?_⟩⟩
  rcases e with rfl|rfl
  · left; norm_num [ramp,blend]
  · right; norm_num [ramp,blend]

theorem slope {z r : ℝ} (h : z=1+r/2) (l : r≤1) : ramp z=r := by
  rw [ramp,min_eq_left (by linarith)]; linarith

theorem endSlope {z : ℝ} (h : 3/2≤z) : ramp z=1 :=
  min_eq_right (by linarith)

theorem bend_left {r : ℝ} (l : 0≤r) (u : r≤1) :
    g.spread g.x (blend r 1 (3/2)) (blend r g.a (g.a+1)) (blend r g.a g.L) := by
  have e : blend r 1 (3/2) = 1+r/2 := by unfold blend; ring
  refine .inr ⟨rfl,by linarith,.inl ⟨by linarith,.inl ⟨?_,?_,?_⟩⟩⟩
  · rw [e]; unfold blend; ring
  · rw [slope e u]
  · unfold blend; nlinarith [g.left]

theorem bend_right {r : ℝ} (l : 0≤r) (u : r≤1) :
    g.spread g.x (blend r (3/2) 1) (blend r (g.b-1) g.b) (blend r g.R g.b) := by
  have e : blend r (3/2) 1 = 1+(1-r)/2 := by unfold blend; ring
  refine .inr ⟨rfl,by linarith,.inl ⟨by linarith,.inr ⟨?_,?_,?_⟩⟩⟩
  · rw [e]; unfold blend; ring
  · rw [slope e (by linarith)]; unfold blend; ring
  · unfold blend; nlinarith [g.right]

theorem flat_left {r : ℝ} (l : 0≤r) (h : r≤1) :
    g.spread g.x (blend r (3/2) 2) (blend r (g.a+1) (g.a+2)) (blend r g.L g.L) := by
  have t := lo (show (3:ℝ)/2≤2 by norm_num) l
  have w := hi (show (3:ℝ)/2≤2 by norm_num) h
  rw [stay]
  refine .inr ⟨rfl,by linarith,?_⟩
  rcases w.eq_or_lt with e|e
  · have : r=1 := by unfold blend at e; linarith
    exact .inr ⟨e,0,by simp [this,blend]⟩
  · refine .inl ⟨e,.inl ⟨?_,?_,g.left.le⟩⟩
    · unfold blend; ring
    · rw [endSlope t]; simp [blend]

theorem flat_right {r : ℝ} (l : 0≤r) (h : r≤1) :
    g.spread g.x (blend r 2 (3/2)) (blend r (g.b-2) (g.b-1)) (blend r g.R g.R) := by
  have t : 3/2≤blend r 2 (3/2) := by unfold blend; linarith
  have w : blend r 2 (3/2)≤2 := by unfold blend; linarith
  rw [stay]
  refine .inr ⟨rfl,by linarith,?_⟩
  rcases w.eq_or_lt with e|e
  · have : r=0 := by unfold blend at e; linarith
    exact .inr ⟨e,1,by simp [this,blend]⟩
  · refine .inl ⟨e,.inr ⟨?_,?_,g.right.le⟩⟩
    · unfold blend; ring
    · rw [endSlope t]; simp [blend]

theorem expand (p : Poly A) (c : g.clear A) :
    Iso (A∪g.arch) (A∪g.roof) := by
  apply Wires.iso _ g.spread_safe (d:=.Y)
  apply Wires.join
  · apply p.fixed
    intro x z y m
    by_cases e : x=g.x
    · subst x
      rcases c y z m with a|⟨rfl,b⟩
      · exact .inl ⟨.inr a,rfl⟩
      · exact g.atCut _ b
    · exact .inl ⟨.inl e,rfl⟩
  unfold arch roof
  repeat' apply Wires.join
  all_goals apply Wires.Y; intro r l u; rw [stay]
  · exact g.bend_left l u
  · exact g.flat_left l u
  · rw [stay]
    exact .inr ⟨rfl,by norm_num,.inr ⟨rfl,r,rfl,rfl⟩⟩
  · exact g.flat_right l u
  · exact g.bend_right l u

end Gate

end
end HardPetal.Warp
