import AffineBounds

namespace HardPetal.Petal
open AmbientTriangle Vertical Warp Set Board
noncomputable section

open MedJM AffineTest

/-- Here 'minimum' quantifies over every realization ambient PL
isotopic in space, independently of whether the calculus connects it. -/
theorem theorem13 {N : ℕ} (o : N%2=1) :
    (∃ w : Word, IsPetalWord w ∧ w.length=N ∧ Iso (curve w) (curve [0]) ∧
      ¬∃ q, Minimal q ∧ ReachableBounded N w q) ↔ 9≤N := by
  rw [←Board.theorem13_grid small_geometric o]
  refine exists_congr fun w => and_congr_right fun v => ?_
  simp only [same_type v least_one.1,minimal_iff]

theorem minimal_five : Minimal (linearWord 2) :=
  ⟨linearWord_isPetalWord _,lower5 AffineTest.five⟩

theorem doubling_peaks :
    ExactPeak (linearWord 3) 5 2 ∧ ExactPeak (linearWord 4) 7 4 ∧
    ExactPeak (linearWord 5) 7 2 ∧ ExactPeak (linearWord 6) 9 4 ∧
    ExactPeak (linearWord 7) 9 2 := by
  obtain ⟨a,b,c,d,e⟩ := doubling_excess
  exact ⟨to_peak a (lower5 seven),to_peak b (lower7 nine),to_peak c (lower7 eleven),
    to_peak d (lower9 thirteen),to_peak e (lower9 fifteen)⟩

open FigureEight

theorem minimal_figure : Minimal target :=
  ⟨(isPetalWordB_true_iff _).mp (by decide +kernel),lower7 figure⟩

theorem reach_figure {w : Word} {e B : ℕ} (a : Exact w 7 e) (s : ReachableBounded B w target) :
    ExactPeak w 7 e := by
  apply to_peak a
  intro q k t
  exact minimal_figure.2 q k ((Petal.path a.1 s).1.symm.trans t)

theorem figure_peaks :
    ExactPeak f 7 4 ∧ ExactPeak f₁ 7 2 ∧ ExactPeak start 7 0 ∧ ExactPeak v 7 0 := by
  obtain ⟨a,b,c,d⟩ := figure_excess
  exact ⟨reach_figure a f_reduces,reach_figure b f₁_two_insertions.bounded,
    reach_figure c bounded_reduction,reach_figure d v_reduces⟩

theorem figure_costs :
    Minimal target ∧ ReachableWithInsertions 13 3 f target ∧
    (∀ B k q, Minimal q → ReachableWithInsertions B k f q → 13≤B ∧ 3≤k) :=
  ⟨minimal_figure,f_three_insertions,
    fun B k q u => figure_cost.2.2 B k q (minimal_iff.mp u).minimum⟩

#print axioms theorem13
#print axioms minimal_five
#print axioms doubling_peaks
#print axioms figure_peaks
#print axioms figure_costs

end
end HardPetal.Petal
