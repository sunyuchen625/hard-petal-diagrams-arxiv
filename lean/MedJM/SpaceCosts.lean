import SpaceMinimum

namespace HardPetal.Space
open AmbientTriangle Flat Set Metric Filter Topology Warp CompactSphere
noncomputable section
variable {G : Type} [Group G] {A B S T : Set V} {p q : V} {r R L : ℝ}

open MedJM Petal
variable {w u v x y : Word} {N n e b : ℕ}

open AffineTest
variable {K : Type} [Field K] {d : ℕ}
theorem transfer_lower (t : distinguish K d e w)
    (h : ∀ {q}, distinguish K d e q → AffineTest.Lower q n) : Lower w n := by
  intro q k z
  have j : distinguish K d e q := (z.invariant (test K d e)).mp t
  exact h j q k (Petal.sound (.refl q))

theorem minimal_five : Least (linearWord 2) :=
  ⟨linearWord_isPetalWord _,transfer_lower AffineTest.five lower5⟩

theorem doubling :
    Peak (linearWord 3) 5 2 ∧ Peak (linearWord 4) 7 4 ∧ Peak (linearWord 5) 7 2 ∧
    Peak (linearWord 6) 9 4 ∧ Peak (linearWord 7) 9 2 := by
  obtain ⟨a,b,c,d,g⟩ := doubling_peaks
  exact ⟨peak a (transfer_lower seven lower5),peak b (transfer_lower nine lower7),
    peak c (transfer_lower eleven lower7),peak d (transfer_lower thirteen lower9),
    peak g (transfer_lower fifteen lower9)⟩

open FigureEight
theorem minimal_figure : Least target :=
  ⟨Petal.minimal_figure.1,transfer_lower figure lower7⟩

theorem eight {H : ℕ} (u : ReachableBounded H w target) (v : ExactPeak w 7 e) :
    Peak w 7 e := peak v (Lower.pass minimal_figure.2 (path v.1 u))

theorem figure_eight :
    Peak f 7 4 ∧ Peak f₁ 7 2 ∧ Peak start 7 0 ∧ Peak FigureEight.v 7 0 := by
  obtain ⟨a,b,c,t⟩ := figure_peaks
  exact ⟨eight f_reduces a,eight f₁_two_insertions.bounded b,eight bounded_reduction c,
    eight v_reduces t⟩

theorem three_required :
    Least target ∧ ReachableWithInsertions 13 3 f target ∧
    (∀ B k q, Least q → ReachableWithInsertions B k f q → 13≤B ∧ 3≤k) :=
  ⟨minimal_figure,f_three_insertions,fun B k q u => figure_costs.2.2 B k q u.local⟩

end
end HardPetal.Space
