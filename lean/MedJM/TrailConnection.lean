import TrailTargets
import StrandUse

namespace HardPetal.Trail
open MedJM Shield PetalDescent
variable {p q r u v : Word} {N B k : ℕ}

open Space Petal Grid Chords
noncomputable section

/-- The input from the completeness direction of the petal Reidemeister
theorem. For unoriented knots we allow the second reading direction at
the start. No constraint on the peak, the minimum or the cost occurs in
the hypothesis. -/
def Connection : Prop := ∀ p q, IsPetalWord p → IsPetalWord q →
  Spherical (curve p) (curve q) → ∃ H, Plain H p q ∨ Plain H (symWord p) q

theorem Connection.moves (c : Connection) (h : IsPetalWord p) (j : IsPetalWord q) :
    Spherical (curve p) (curve q) ↔ Nonempty (Path p q) := by
  constructor
  · intro f
    obtain ⟨H,a|a⟩ := c p q h j f
    · obtain ⟨t,_⟩ := ordinary_iff.mp a
      exact ⟨t⟩
    obtain ⟨t,_⟩ := ordinary_iff.mp a
    exact ⟨.step .reflect rfl t⟩
  rintro ⟨t⟩
  exact (change t h).2

theorem Connection.reduces (c : Connection) (h : IsPetalWord p) :
    ReducibleToMinimum p := by
  apply of_connectivity h
  intro u g x
  obtain ⟨t⟩ := (c.moves h g).mp x
  exact path_same h t.bounded

/-- After the cited connectivity result, the least peak is attained
by a finite path to a shortest representative in the spherical model. -/
theorem Connection.value (c : Connection) (h : IsPetalWord p) :
    let r := c.reduces h
    excess p r%2=0 ∧
    IsLeast {i : ℕ | ∃ q, Least q ∧ ∃ t : Path p q, t.peak=i} (p.length+excess p r) := by
  have r := c.reduces h
  refine ⟨(even_excess h r).2,?_⟩
  have g := minimum r
  have f := peak_length r
  change IsLeast _ (p.length+excess p r)
  rwa [show p.length+excess p r=leastPeak p r by unfold excess;omega]

theorem Connection.linear (c : Connection) (n : ℕ) (h : 3≤n) :
    ∃ r : ReducibleToMinimum (linearWord n), 2≤excess _ r :=
  ⟨_,(doubling_positive n h).2.2 (c.reduces (linearWord_isPetalWord n))⟩

theorem Connection.larger (c : Connection) {D m : ℕ} {b : Bool}
    (l : Shape N D m b) (a : 3≤D) (k : 2≤m)
    (bound : petalNumber _ (Strand.positive_presented l) ≤ 2*turns D m b+1-2*(turns D m b/D)) :
    ∃ r : ReducibleToMinimum (stride N D), 4≤excess _ r :=
  ⟨_,(Strand.application l a k bound).2.2.2 (c.reduces l.word)⟩

end
end HardPetal.Trail
