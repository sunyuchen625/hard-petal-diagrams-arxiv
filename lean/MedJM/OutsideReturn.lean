import OutsideReverse

namespace HardPetal.Petal.Fill.Outside
open AmbientTriangle Vertical Warp Set Board Roof Cut Petal.Fill.Star Topology Filter
noncomputable section
variable {n i j k : ℕ} {d : Labels} {A B C X : V} {K U D : Set V}
  {a b z r t s u : ℝ} {P Q T : Petal.Plane} {O F G : Plane}

theorem reverse_lobe (P : Plane) (A B : V) (U : Set V) :
    lobe P A B U=lobe P B A U := by
  unfold lobe loop
  rw [segment_symm ℝ P (view A),segment_symm ℝ (view B) P]
  ac_rfl

theorem reverse_strokes (O : Plane) (h : Labels) (L R : ℕ → V) :
    strokes n O (rewind n h) (fun i => R (back n i)) (fun i => L (back n i)) =
      strokes n O h L R := by
  unfold strokes
  rw [←reindex (n:=n) (fun i =>
    arc (over O (h i)) (L i) ∪ arc (over O (h (i+1))) (R i))]
  apply iUnion_congr
  intro i
  apply iUnion_congr
  intro g
  change i<2*n+1 at g
  dsimp only [back,rewind]
  rw [show 2*n+1-i=2*n-i+1 by omega,show 2*n+1-(i+1)=2*n-i by omega,union_comm]

namespace Drawing
variable (p : Drawing n K)

theorem other_transverse (a : i<2*n+1) (b : j<2*n+1) (g : i≠j) :
    det (p.R i) (p.R j)≠0 := by
  obtain ⟨c,h,e⟩ := p.straight j b
  change p.R j=(-c) • p.L _ at e
  rw [e,show det (p.R i) ((-c) • p.L ((j+1)%(2*n+1)))=
    -c*det (p.R i) (p.L ((j+1)%(2*n+1))) by simp [det];ring]
  exact mul_ne_zero (neg_ne_zero.mpr h.ne') (p.independent a (advance b) (distinct_next a b g))

theorem opposite_way (a : i<2*n+1) :
    ∃ c : ℝ, 0<c ∧ p.L (back n i)=(-c) • p.R (back n ((i+1)%(2*n+1))) := by
  obtain ⟨c,h,e⟩ := p.straight _ (index n ((i+1)%(2*n+1)))
  rw [next_back a] at e
  refine ⟨c⁻¹,inv_pos.mpr h,?_⟩
  unfold L R
  rw [e,smul_smul,neg_mul_neg,inv_mul_cancel₀ h.ne',one_smul]

/-- Reverse the parametrization. No coordinate of space changes. -/
def reverse : Drawing n K where
  count := p.count
  center := p.center
  height := rewind n p.height
  distinct := rewound p.distinct
  left i := p.right (back n i)
  right i := p.left (back n i)
  straight _ a := p.opposite_way a
  transverse _ a _ b d :=
    p.other_transverse (index ..) (index ..) (distinct_back a b d)
  outer i := p.outer (back n i)
  simple _ _ := reverse_chain (p.simple _ (index ..))
  apart _ a _ b g := p.apart _ (index ..) _ (index ..) (distinct_back a b g)
  touch := by
    intro i _
    rw [reverse_strokes,Set.pair_comm]
    exact p.touch _ (index ..)
  trace := by rw [reverse_strokes,reindex]; exact p.trace
  clear := by
    intro i a j b k P v e
    rw [reverse_lobe] at v
    rw [reverse_lobe]
    exact p.clear _ (index ..) _ (index ..) (distinct_back a b k) _ v e

theorem reverse_turn (a : det (p.L 0) (p.R 0)<0) :
    0<det (p.reverse.L 0) (p.reverse.R 0) := by
  have h := (p.orientation (index n 0)).not.mpr a.not_gt
  change 0<det (p.R (back n 0)) (p.L (back n 0))
  rw [det_swap]
  exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp h) (p.turn (index ..)))

end Drawing

end
end HardPetal.Petal.Fill.Outside
