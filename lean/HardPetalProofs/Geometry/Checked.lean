import ManuscriptRows
import Polyhedral
namespace AmbientTriangle
def PolyhedralMap (H : W → W) := Polyhedral (fun u=>(H u).1) ∧ Polyhedral (fun u=>(H u).2.1) ∧
  Polyhedral (fun u=>(H u).2.2.1) ∧ Polyhedral (fun u=>(H u).2.2.2)
theorem PLMap.polyhedral {H : W→W} (h : PLMap H) : PolyhedralMap H :=
  ⟨h.t.polyhedral,h.x.polyhedral,h.y.polyhedral,h.z.polyhedral⟩
end AmbientTriangle
namespace ReturnGrid
open AmbientTriangle Set
theorem checkedStep {k : ℤ} (hk : 1≤k) (s : Move) :
    let l := layout k s.branch
    rectangle (s.cut l).disk ∩ remaining s l = {point (s.cut l).tips.a,point (s.cut l).tips.b} ∧
    ∃h : RelMove (remaining s l) (strand s l true) (strand s l false), PolyhedralMap h.H ∧ PolyhedralMap h.H.symm := by
  obtain ⟨h⟩ := relativeDiskMove hk s
  exact ⟨actualClosedDisk hk s,h,h.forward.polyhedral,h.backward.polyhedral⟩
theorem checkedLemma31 {k : ℤ} (hk : 1≤k) (b : Branch) :
    let l := layout k b
    Topology.IsClosedEmbedding (embed l.n.toNat) ∧
    ∃h : RelMove (static l) (Set.range (embed l.n.toNat)) (diagram b l (finalStage b)),
      PolyhedralMap h.H ∧ PolyhedralMap h.H.symm := by
  obtain ⟨he,⟨h⟩⟩ := lemma31 hk b
  exact ⟨he,h,h.forward.polyhedral,h.backward.polyhedral⟩
theorem manuscriptStep {k : ℤ} (hk : 1≤k) (s : Move) :
    let l := layout k s.branch
    let m := manuscriptChart.map
    (m '' rectangle (s.cut l).disk) ∩ (m '' remaining s l) =
        {m (point (s.cut l).tips.a),m (point (s.cut l).tips.b)} ∧
    ∃h : RelMove (m '' remaining s l) (m '' strand s l true) (m '' strand s l false),
      PolyhedralMap h.H ∧ PolyhedralMap h.H.symm := by
  dsimp only
  obtain ⟨he,⟨h,_,_⟩⟩ := checkedStep hk s
  constructor
  · rw [←Set.image_inter manuscriptChart.map.injective,he]; simp
  · let g := h.transport manuscriptChart
    exact ⟨g,g.forward.polyhedral,g.backward.polyhedral⟩
theorem manuscriptLemma31 {k : ℤ} (hk : 1≤k) (b : Branch) :
    let l := layout k b
    let E := manuscriptChart.map ∘ embed l.n.toNat
    Topology.IsClosedEmbedding E ∧
    ∃h : RelMove (manuscriptChart.map '' static l) (Set.range E)
        (manuscriptChart.map '' diagram b l (finalStage b)),
      PolyhedralMap h.H ∧ PolyhedralMap h.H.symm := by
  let l := layout k b
  obtain ⟨he,⟨h⟩⟩ := lemma31 hk b
  let g := h.transport manuscriptChart
  have im : manuscriptChart.map '' Set.range (embed l.n.toNat) = Set.range (manuscriptChart.map ∘ embed l.n.toNat) :=
    by
      ext p; constructor
      · rintro ⟨_,⟨q,rfl⟩,rfl⟩; exact ⟨q,rfl⟩
      · rintro ⟨q,rfl⟩; exact ⟨_,⟨q,rfl⟩,rfl⟩
  dsimp only
  refine ⟨manuscriptChart.map.isClosedEmbedding.comp he,?_⟩
  rw [←im]
  exact ⟨g,g.forward.polyhedral,g.backward.polyhedral⟩
end ReturnGrid
#print axioms ReturnGrid.checkedStep
#print axioms ReturnGrid.checkedLemma31
#print axioms ReturnGrid.paperColumns
#print axioms ReturnGrid.paperRows
#print axioms ReturnGrid.finalEdges
#print axioms ReturnGrid.finalSpines

#print axioms ReturnGrid.manuscriptLemma31
#print axioms ReturnGrid.rowEndpoints

#print axioms ReturnGrid.manuscriptStep
