import CutMeet

namespace HardPetal.Petal.Fill.Cut
open AmbientTriangle Vertical Warp Set Board Roof
noncomputable section
variable {n i j k : ℕ} {d : Labels} {A B C X : V} {K U D : Set V}
  {x z r t s u δ : ℝ}

/-- Polygonal data for a diagram in a chart centered at (0,n). Each petal
is traced out along one ray, across a simple broken line, then back along the
next ray. The outer arcs are given only by their boundaries. -/
structure Boundary (n : ℕ) (K : Set V) where
  count : 1≤n
  g : Germs n
  curve : ℕ → Set V
  simple : ∀ i<2*n+1, Plain (g.out i 0) (g.out i 1) (curve i)
  apart : ∀ i<2*n+1, ∀ j<2*n+1, i≠j → Disjoint (view '' curve i) (view '' curve j)
  meet : ∀ i<2*n+1, Seam (curve i) g.allArms {g.out i 0,g.out i 1}
  trace : K=g.allArms ∪ ⋃ i∈slots (2*n+1), curve i

namespace Boundary
variable (p : Boundary n K)

def rest := ⋃ i∈slots (2*n+1), p.curve i

theorem rest_poly : Poly p.rest :=
  .finite (finite_Iio _) fun i m => (p.simple i m).poly

include p in
theorem poly : Poly K := by
  rw [p.trace]
  exact p.g.arms_poly.join p.rest_poly

theorem meets (a : i<2*n+1) (b : j<2*n+1) (v : Tip t)
    (s : 0≤r) (h : r≤p.g.reach j t) (w : A∈p.curve i)
    (e : view A=view (p.g.point j t r)) :
    i=j ∧ r=p.g.reach j t ∧ A=p.g.point j t r := by
  obtain ⟨q,m⟩ := p.meet i a A w _ (p.g.in_arms b v s h) e
  refine ⟨?_,?_,q⟩
  · rcases m with l|l
    · rw [l] at e
      exact (Germs.tips p.count a b (.inl rfl) v e (p.g.pos _ a _ (.inl rfl)) s).1
    rw [l] at e
    exact (Germs.tips p.count a b (.inr rfl) v e (p.g.pos _ a _ (.inr rfl)) s).1
  rcases m with l|l
  · rw [l] at e
    obtain ⟨rfl,y,k⟩ := Germs.tips p.count a b (.inl rfl) v e (p.g.pos _ a _ (.inl rfl)) s
    rw [←k];exact y.symm
  rw [l] at e
  obtain ⟨rfl,y,k⟩ := Germs.tips p.count a b (.inr rfl) v e (p.g.pos _ a _ (.inr rfl)) s
  rw [←k];exact y.symm

theorem away_from_origin (z : A∈p.rest) : proj n A≠0 := by
  obtain ⟨i,a,u⟩ := mem_iUnion₂.mp z
  have h := p.g.pos i a 0 (.inl rfl)
  intro e
  have f : view A=view (p.g.point i 0 0) := by
    rw [(p.g.point_zero i).1]
    simp [proj] at e
    simp [view,apex,e.1,sub_eq_zero.mp e.2]
  exact h.ne (p.meets a a (.inl rfl) le_rfl h.le u f).2.1
end Boundary

end
end HardPetal.Petal.Fill.Cut
