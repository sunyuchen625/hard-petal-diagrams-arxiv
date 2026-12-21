import SpaceExcess
import RunsFinish
import DrawingFigureKnot

namespace HardPetal.Space
open AmbientTriangle Flat Set Metric Filter Topology Warp CompactSphere
noncomputable section
variable {G : Type} [Group G] {A B S T : Set V} {p q : V} {r R L : ℝ}

open MedJM Petal
variable {w u v x y : Word} {N n e b : ℕ}


/-- First descent versus descent to a minimum, after Theorem 1.2.
For k > 1 the continuation already ends below the first descent. -/
theorem first_minimal {k : ℕ} (h : 1≤k) (v : IsPetalWord w)
    (s : related (linearWord (2*k+1)) w) (g : w.length=4*k+1) :
    Least w ↔ k=1 := by
  obtain ⟨q,i,j,e,_,m⟩ := Runs.continuation k h
  have a := path (linearWord_isPetalWord _) (i.join j).plain.bounded
  constructor
  · intro p
    have := p.2 _ ((i.join j).plain.bounded.preserves_isPetalWord
      (linearWord_isPetalWord _)) (s.symm.trans a)
    omega
  rintro rfl
  exact (at_minimum (m (by decide)) a v s).mpr (by omega)

theorem four_endpoint {k : ℕ} (h : 1≤k) :
    Least (PetalDescent.W (k-1)) ↔ k=1 := by
  have d := (Runs.start k h).plain.bounded
  have f := linearWord_isPetalWord (2*k+1)
  exact first_minimal h (d.preserves_isPetalWord f) (path f d)
    (by simp [PetalDescent.W];omega)

open Drawing.Four
theorem figure_number :
    ∃ p : Presented closure, petalNumber closure p=7 := by
  let p : Presented closure := ⟨Drawing.Four.small,FigureEight.target,minimal_figure.1,figure.1.symm⟩
  exact ⟨p,((minimal_length p minimal_figure.1 figure.1.symm).mp minimal_figure).symm⟩

theorem positive_value (v : IsPetalWord w) (r : ReducibleToMinimum w) :
    Blocked w ↔ 2≤excess w r := by
  rw [blocked_iff r]
  have := (even_excess v r).2
  omega

theorem reflected (v : IsPetalWord w) (r : ReducibleToMinimum w) :
    ∃ s : ReducibleToMinimum (compWord w),
    leastPeak (compWord w) s=leastPeak w r ∧ excess (compWord w) s=excess w r := by
  have a := (actual_peak v r).mirror
  refine ⟨a.reduce,?_,a.values.2.2⟩
  rw [a.values.2.1,(peak_length r).2.symm,compWord_length]

end
end HardPetal.Space
