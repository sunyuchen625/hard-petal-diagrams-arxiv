import RibbonCircle

namespace HardPetal.Bridge
open PetalProjection ReturnGrid Surface Motion Atlas
noncomputable section

/-- A concrete polygonal lift for every prescribed overpass function. -/
def canonical {m : ℕ} (o : Fin m → Bool) : Heights o where
  atCross j b := if b=o j then 1 else -1
  atMiddle _ := 0
  onRay d i r := if i then 0 else (1-r.val)*(if d.firstPass=o d.label then 1 else -1)
  junction d := by simp [stop]
  crossing d := by simp [start]
  middle d := rfl
  over j := by cases h : o j <;> norm_num
  poly d i := by
    let w : ℝ := if i then 0 else if d.firstPass=o d.label then 1 else -1
    let p : AmbientTriangle.Piece := ⟨[],w,0,-w,0,0⟩
    refine ⟨[p],fun _ => ⟨p,by simp,by simp [p,AmbientTriangle.Piece.contains]⟩,?_⟩
    intro q h r _
    obtain rfl := List.mem_singleton.mp h
    cases i <;> simp [p,w,arg,AmbientTriangle.LinearForm.val]
    split <;> ring

variable {S : Type*} [TopologicalSpace S] [T2Space S] {c : Placement S}
variable {k : ℕ} {b : Branch}

/-- Lemma 3.2 in signed PL charts, for arbitrary independent
polygonal heights. The two sets are embedded circles. Their
identification is induced by a PL ambient isotopy in the suspension. -/
theorem lemma32 (hk : 1≤k) (i : Inputs c k b) (a : Flat i)
    (x : Heights (polygonOver k b)) (y : Heights (braidOver k b)) :
    ∃ R : ℝ, 0<R ∧ fits x R ∧ fits y R ∧
      Nonempty (AddCircle (1:ℝ) ≃ₜ ↥(locus c i.u x R)) ∧
      Nonempty (AddCircle (1:ℝ) ≃ₜ ↥(locus c i.v y R)) ∧
      Isotopic (locus c i.u x R) (locus c i.v y R) := by
  obtain ⟨R,p,l,r,_,_,h⟩ := closedBraid hk i a x y
  exact ⟨R,p,l,r,Tour.circle i.u x l (by omega) p,Tour.circle i.v y r (by omega) p,h⟩

theorem displayed (hk : 1≤k) (i : Inputs c k b) (a : Flat i) :
    ∃ R : ℝ, 0<R ∧
      Isotopic (locus c i.u (canonical (polygonOver k b)) R)
        (locus c i.v (canonical (braidOver k b)) R) := by
  obtain ⟨R,p,_,_,_,_,h⟩ := lemma32 hk i a (canonical _) (canonical _)
  exact ⟨R,p,h⟩

end
end HardPetal.Bridge
#print axioms HardPetal.Bridge.lemma32
#print axioms HardPetal.Bridge.displayed
