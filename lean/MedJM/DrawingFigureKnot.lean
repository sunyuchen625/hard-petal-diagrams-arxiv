import DrawingFigureScan
import SpaceCosts

namespace HardPetal.Drawing
open AmbientTriangle Vertical Warp Set

namespace Four
open FigureEight
open Petal

theorem uncut : Iso (curve target) closure :=
  (grid_curve Space.minimal_figure.1).symm.trans geometric

theorem closed : Knot closure :=
  geometric.knot (Board.word_knot Space.minimal_figure.1)

theorem small : IsCompact closure := by
  obtain ⟨g⟩ := uncut.identify
  let _ := isCompact_iff_compactSpace.mp (Space.compact target)
  exact isCompact_iff_compactSpace.mpr g.compactSpace

theorem identifies {w : Word} {n : ℕ} (h : IsPetalWord w) (k : ReachableBounded n w target) :
    Iso (curve w) closure ∧ Space.Spherical (curve w) closure := by
  have a := (Petal.path h k).1.trans uncut
  exact ⟨a,Space.realized (Space.compact _) a⟩

/-- The seven-petal word and the four words used in the peak
calculations all realize the same closed three-braid. -/
theorem figure :
    Space.Spherical (curve target) closure ∧
    Space.Spherical (curve f) closure ∧
    Space.Spherical (curve f₁) closure ∧
    Space.Spherical (curve start) closure ∧
    Space.Spherical (curve FigureEight.v) closure := by
  obtain ⟨p,q,r,s⟩ := Space.figure_eight
  exact ⟨Space.realized (Space.compact _) uncut,
    (identifies p.1 f_reduces).2,(identifies q.1 f₁_two_insertions.bounded).2,
    (identifies r.1 bounded_reduction).2,(identifies s.1 v_reduces).2⟩

theorem minimal :
    (∃ w, IsPetalWord w ∧ Space.Spherical (curve w) closure ∧ w.length=7) ∧
    ∀ w, IsPetalWord w → Space.Spherical (curve w) closure → 7≤w.length := by
  refine ⟨⟨target,Space.minimal_figure.1,figure.1,rfl⟩,fun w v e => ?_⟩
  exact Space.minimal_figure.2 _ v
    (figure.1.trans e.symm (Space.compact _) small (Space.compact _))

#print axioms figure
#print axioms minimal
end Four
end HardPetal.Drawing
