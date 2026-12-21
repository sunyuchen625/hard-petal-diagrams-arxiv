import BoardDepth

namespace HardPetal.Board
open AmbientTriangle Vertical Warp Set
noncomputable section

variable {n i j : ℕ} {x y X : Labels} {a b c f r s : ℝ}

theorem separate.disjoint (h : separate a b c f) : b≠c ∧ a≠f := by
  rcases le_total a b with g|g <;> rcases le_total c f with k|k <;>
    simp only [separate,outside,min_eq_left,min_eq_right,max_eq_left,max_eq_right,g,k] at h <;>
    grind

def Pass (n : ℕ) (x X y : Labels) : Prop :=
  ∀ i<n, ∀ j<n, x i < x j → X j < X i → separate (y i) (y (i+1)) (y j) (y (j+1))

theorem Pass.end_order (g : Pass n x X y) (p : Row n x) (q : Row n X)
    (u : Row n y) (l : i<n) :
    (x i < x (i+1) ↔ X i < X (i+1)) ∧ (x (i+1)<x i ↔ X (i+1)<X i) := by
  obtain ⟨j,m,e⟩ := next l
  have a : ¬(x i < x j ∧ X j < X i) :=
    fun t => (g _ l _ m t.1 t.2).disjoint.1 (e _ u)
  have b : ¬(x j < x i ∧ X i < X j) :=
    fun t => (g _ m _ l t.1 t.2).disjoint.2 (e _ u).symm
  have c : x i=x j ↔ X i=X j :=
    ⟨fun h => congrArg X (p.uniq l m h),fun h => congrArg x (q.uniq l m h)⟩
  rw [e _ p,e _ q]
  grind

def move (n : ℕ) (x X y : Labels) (v z t w : ℝ) :=
  (z=0 ∧ ∃ i<n, v=y (i+1) ∧ ∃ r, t=blend r (x i) (x (i+1)) ∧ w=blend r (X i) (X (i+1))) ∨
  (0<z ∧ ∃ i<n, t=x i ∧ w=X i ∧ crown (y i) (y (i+1)) (depth (y i) (y (i+1))) v z)

theorem Pass.move_safe (g : Pass n x X y) (p : Row n x) (q : Row n X)
    (u : Row n y) : Safe (move n x X y) := by
  rintro v z _ _ _ _ (⟨rfl,i,l,rfl,r,rfl,rfl⟩|⟨a,i,l,rfl,rfl,b⟩)
    (⟨e,j,m,w,s,rfl,rfl⟩|⟨c,j,m,rfl,rfl,d⟩)
  · obtain rfl := u.of_succ l m w
    exact order_line (g.end_order p q u l).1 (g.end_order p q u l).2
  · exact (lt_irrefl _ c).elim
  · exact (ne_of_gt a e).elim
  · have e : x i<x j → X i<X j := by
      intro t
      rcases lt_trichotomy (X i) (X j) with k|k|k
      · exact k
      · exact (ne_of_lt t (congrArg x (q.uniq l m k))).elim
      exact ((g _ l _ m t k).no b d).elim
    exact ⟨fun k => k.eq_or_lt.elim (fun r => (congrArg X (p.uniq l m r)).le)
      (fun t => (e t).le),e⟩

end
end HardPetal.Board
