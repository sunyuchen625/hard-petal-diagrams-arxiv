import WarpSpread

namespace HardPetal.Warp
open AmbientTriangle Vertical Set
noncomputable section

namespace Gate
variable (g : Gate) {A : Set V}

def lower (y z : ℝ) :=
  (y≤g.a ∧ y=blend (2*(z-1)) g.a g.L) ∨
  (g.b≤y ∧ y=blend (2*(z-1)) g.b g.R)

theorem unique {y z t : ℝ} (a : g.lower y z) (b : g.lower y t) : z=t := by
  have u := g.gap
  rcases a with ⟨h,k⟩|⟨h,k⟩ <;> rcases b with ⟨l,r⟩|⟨l,r⟩
  · have e : (2*(z-t))*(g.a-g.L)=0 := by unfold blend at *; linarith
    rcases mul_eq_zero.mp e with e|e <;> linarith [g.left]
  · linarith
  · linarith
  · have e : (2*(z-t))*(g.b-g.R)=0 := by unfold blend at *; linarith
    rcases mul_eq_zero.mp e with e|e <;> linarith [g.right]

def press (x y z h : ℝ) :=
  ((x≠g.x ∨ z<1) ∧ z=h) ∨ (x=g.x ∧ 1≤z ∧
    ((z≤3/2 ∧ g.lower y z ∧ h=1) ∨ (3/2<z ∧ h=2*z-2)))

theorem press_safe : Safe g.press := by
  intro x y u v w z h k
  have p : g.lower y u → g.lower y w → u=w := fun a b => g.unique a b
  unfold press at h k
  grind

theorem base (y : ℝ) (e : y=g.a ∨ y=g.b) : g.press g.x y 1 1 := by
  refine .inr ⟨rfl,le_rfl,.inl ⟨by norm_num,?_,rfl⟩⟩
  rcases e with rfl|rfl
  · left; simp [blend]
  · right; simp [blend]

theorem side {y z h : ℝ} (e : y=g.L ∨ y=g.R) (t : 3/2≤z) (m : h=2*z-2) :
    g.press g.x y z h := by
  refine .inr ⟨rfl,by linarith,?_⟩
  rcases t.eq_or_lt with rfl|a
  · refine .inl ⟨le_rfl,?_,by linarith⟩
    rcases e with rfl|rfl
    · exact .inl ⟨g.left.le,by norm_num [blend]⟩
    · exact .inr ⟨g.right.le,by norm_num [blend]⟩
  · exact .inr ⟨a,m⟩

theorem straighten (p : Poly A) (c : g.clear A) :
    Iso (A∪g.roof) (A∪g.finish) := by
  apply Wires.iso _ g.press_safe (d:=.Z)
  apply Wires.join
  · apply p.fixed
    intro x y z m
    by_cases e : x=g.x
    · subst x
      rcases c y z m with a|⟨rfl,b⟩
      · exact .inl ⟨.inr a,rfl⟩
      · exact g.base _ b
    · exact .inl ⟨.inl e,rfl⟩
  unfold roof finish bridge
  simp only [←union_assoc]
  repeat' apply Wires.join
  all_goals apply Wires.Z; intro r l u; rw [stay]
  · refine .inr ⟨rfl,?_,.inl ⟨?_,.inl ⟨?_,?_⟩,stay ..⟩⟩
    · unfold blend; linarith
    · unfold blend; linarith
    · unfold blend; nlinarith [g.left]
    · unfold blend; ring
  · rw [stay]
    apply g.side (.inl rfl) <;> unfold blend <;> linarith
  · rw [stay]
    exact .inr ⟨rfl,by norm_num,.inr ⟨by norm_num,by norm_num⟩⟩
  · rw [stay]
    apply g.side (.inr rfl) <;> unfold blend <;> linarith
  · refine .inr ⟨rfl,?_,.inl ⟨?_,.inr ⟨?_,?_⟩,stay ..⟩⟩
    · unfold blend; linarith
    · unfold blend; linarith
    · unfold blend; nlinarith [g.right]
    · unfold blend; ring

theorem around (p : Poly A) (c : g.clear A) :
    Iso (A∪g.initial) (A∪g.finish) :=
  ((g.raise p c).trans (g.expand p c)).trans (g.straighten p c)
end Gate

end
end HardPetal.Warp
