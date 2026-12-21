import CutAngles

namespace HardPetal.Petal.Fill.Cut
open AmbientTriangle Vertical Warp Set Board Roof
noncomputable section
variable {n i j k : ℕ} {d : Labels} {A B C X : V} {K U D : Set V}
  {x z r t s u δ : ℝ}

namespace Boundary
variable {p : Boundary n K}

open Space

/-- No word, ambient map, disk or limiting argument is supplied by a reader.
The raw outer arcs and the heights on the crossing strands determine the
word and the spherical knot. -/
theorem unlabelled (p : Boundary n K) :
    let w := p.read
    IsPetalWord w ∧ w.length=2*n+1 ∧
    (∀ i<2*n+1, ∀ j<2*n+1, w[i]!≤w[j]! ↔ p.g.h i≤p.g.h j) ∧
    {a∈K | proj n a=0}=range (fun i : Fin (2*n+1) => apex n (p.g.h i)) ∧
    Function.Injective (fun i : Fin (2*n+1) => apex n (p.g.h i)) ∧
    (∀ a∈K, ∀ b∈K, proj n a=proj n b → proj n a≠0 → a=b) ∧
    (∀ i<2*n+1, 0<det (p.g.depart i) (p.g.arrive i)) ∧
    (∀ i<2*n+1, det (p.g.arrive i) (p.g.depart ((i+1)%(2*n+1)))=0 ∧
      (p.g.arrive i).2*(p.g.depart ((i+1)%(2*n+1))).2<0) ∧
    (∀ i<2*n+1, ∀ j<2*n+1, i≠j → det (p.g.depart i) (p.g.depart j)≠0) ∧
    Poly K ∧ Knot K ∧ Iso K (Petal.curve w) ∧ Spherical K (Petal.curve w) := by
  refine ⟨p.valid,p.length,fun _ a _ => p.faithful a,p.central,?_,?_,
    fun _ => p.g.positive p.count,fun _ => p.g.straight p.count,
    fun _ u _ => p.g.transverse u,p.poly,p.knot,p.standard,p.actual⟩
  · intro i j e
    exact Fin.ext (p.g.row.uniq i.isLt j.isLt (congrArg (fun z : V => z.2.1) e))
  intro a u b v e
  apply p.outside u v
  simpa [view,proj] using e

end Boundary

end
end HardPetal.Petal.Fill.Cut
