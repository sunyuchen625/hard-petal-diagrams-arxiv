import WarpCompact
import WarpDoubling
import PolygonalChord
import CircleDomain

namespace HardPetal.Warp
open AmbientTriangle Vertical Set
noncomputable section

open PetalProjection ReturnGrid
variable {k : ℕ} {A B : Set V}

theorem Iso.identify (h : Iso A B) : Nonempty (↥A ≃ₜ ↥B) := by
  obtain ⟨_,_,⟨p⟩⟩ := h
  have e : slice p.H p.level 1 '' A=B := p.finish
  rw [←e]
  exact ⟨(slice p.H p.level 1).image A⟩

theorem Iso.transport (h : Iso A B) (p : IsCompact A) (d : Chart) :
    Iso (d.map '' A) (d.map '' B) := by
  obtain ⟨_,_,⟨m⟩⟩ := h
  exact Cutoff.compact (m.transport d) (p.image d.map.continuous)

def Knot (A : Set V) := Nonempty (AddCircle (1:ℝ) ≃ₜ ↥A)

theorem Iso.knot (h : Iso A B) (a : Knot A) : Knot B :=
  a.elim fun x => h.identify.elim fun y => ⟨x.trans y⟩

theorem original (hk : 1≤k) (b : Branch) :
    let l := layout k b
    let P := range (embed l.n.toNat)
    let F := diagram b l (finalStage b)
    let C := chordDiagram b l
    IsCompact P ∧ Knot P ∧ Iso P F ∧ Iso P C ∧ Iso P (standard k b) := by
  dsimp only
  have e : (1:ℤ)≤k := by omega
  obtain ⟨em,⟨a⟩⟩ := lemma31 e b
  obtain ⟨c,_,_⟩ := globalPolygonalChordReplace e b
  have h := isCompact_range em.continuous
  have ac := (narrow a (empty_subset _)).comp (narrow c (empty_subset _))
  exact ⟨h,⟨(polygonCircle _).symm.trans em.toIsEmbedding.toHomeomorph⟩,
    Cutoff.compact a h,Cutoff.compact ac h,doubling hk b⟩

/-- The displaced and polygonal diagrams in Lemma 3.2 are single
embedded circles and are compactly PL ambient isotopic to an explicit
two-strand closure. The proof passes back through the original grid. -/
theorem lemma32 (hk : 1≤k) (b : Branch) :
    let l := layout k b
    let F := diagram b l (finalStage b)
    let C := chordDiagram b l
    let T := closed (List.replicate (2*k+1) (decide (0<signFor b)))
    Knot F ∧ Knot C ∧ Knot T ∧ Iso F T ∧ Iso C T := by
  have e : decide (0<signFor b)=over b := by cases b <;> rfl
  dsimp only
  rw [e]
  obtain ⟨_,p,f,c,u⟩ := original hk b
  exact ⟨f.knot p,c.knot p,u.knot p,f.symm.trans u,c.symm.trans u⟩

theorem manuscript32 (hk : 1≤k) (b : Branch) :
    let l := layout k b
    let M := manuscriptChart.map
    let T := M '' standard k b
    Iso (M '' diagram b l (finalStage b)) T ∧ Iso (M '' chordDiagram b l) T := by
  obtain ⟨h,_,f,c,u⟩ := original hk b
  have t := u.transport h manuscriptChart
  exact ⟨(f.transport h manuscriptChart).symm.trans t,
    (c.transport h manuscriptChart).symm.trans t⟩

end
end HardPetal.Warp
#print axioms HardPetal.Warp.Cutoff.localized
#print axioms HardPetal.Warp.lemma32
#print axioms HardPetal.Warp.manuscript32
