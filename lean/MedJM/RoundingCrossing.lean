import RoundingWhole
import Proofs

namespace PetalProjection.Rounded
open ReturnGrid Set
noncomputable section


variable {k : ℤ} {b : Branch} {i j : Tag}

/-- Over every labelled intersection the chord lift has exactly the
two listed points, down to the depth coordinate. -/
theorem heights (hk : 1≤k) (h : actual k b (i,j)) (z : ℝ) :
    let l := layout k b
    let v := edge b l i
    let u := edge b l j
    let x := planar (crossesAt v u)
    atZ x z ∈ chordDiagram b l ↔ z=v.a.z ∨ z=u.a.z := by
  let l := layout k b
  let v := edge b l i
  let u := edge b l j
  let x := planar (crossesAt v u)
  have a : doublePoint (regularized b l 1) x :=
    (doubleIff hk b _).mpr ⟨_,h,rfl⟩
  have e := (double_locus hk b x).mpr a
  change atZ x z ∈ chordDiagram b (layout k b) ↔ z=v.a.z ∨ z=u.a.z
  rw [fiber hk b x e (atZ x z) rfl]
  constructor
  · exact fun g => twoHeights hk b h g (show proj (atZ x z)=x from rfl)
  intro s
  obtain ⟨p,y,q,w,c,d,n⟩ := a
  have f : atZ x p.2.2=p := by rw [←c];rfl
  have g : atZ x q.2.2=q := by rw [←d];rfl
  have m : p.2.2≠q.2.2 := fun h => n (f.symm.trans ((congrArg (atZ x) h).trans g))
  have r : z=p.2.2 ∨ z=q.2.2 := by
    rcases twoHeights hk b h y c with r|r <;>
      rcases twoHeights hk b h w d with t|t <;>
      rcases s with s|s <;> first
      | exact (m (r.trans t.symm)).elim
      | exact Or.inl (s.trans r.symm)
      | exact Or.inr (s.trans t.symm)
  rcases r with rfl|rfl
  · rwa [f]
  rwa [g]

def crossings (b : Branch) (k : ℕ) :=
  {x : Plane // doublePoint (manuscriptChart.map '' chordDiagram b (layout k b)) x}

def paper (b : Branch) (k : ℕ) (h : 1≤k) : Fin (2*k+1) ≃ crossings b k :=
  let d := (pointEquiv k h b).trans (paperEquiv _)
  d.trans (Equiv.subtypeEquivRight fun x => by
    rw [←rowCoords.apply_symm_apply x,imageDouble,imageDouble]
    exact (double_locus (k:=(k:ℤ)) (by omega) b _).symm)

theorem point (b : Branch) (k : ℕ) (h : 1≤k) (i : Fin (2*k+1)) :
    (paper b k h i).val=rowCoords (planar (labelPoint b k i.val)) := rfl

theorem count (b : Branch) (k : ℕ) (h : 1≤k) : Nat.card (crossings b k)=2*k+1 :=
  (Nat.card_congr (paper b k h).symm).trans (Nat.card_fin _)

end
end PetalProjection.Rounded
