import NormalizedDisk
import Compose
namespace ReturnGrid
noncomputable section
open AmbientTriangle Set

/-- The ambient isotopy for one specific cut, with its actual remaining
polygonal strands fixed pointwise throughout the motion. -/
theorem relativeDiskMove {k : ℤ} (hk : 1≤k) (s : Move) :
    let l := layout k s.branch
    Nonempty (RelMove (remaining s l) (strand s l true) (strand s l false)) := by
  let l := layout k s.branch
  let f := frame s l
  let d := (f.chart (sideLengths hk s)).then f.sh.template.inverse
  obtain ⟨L,hL⟩ := finiteRemaining hk s
  have disk (p : Space) : d.map p ∈triangle ↔ p∈rectangle (s.cut l).disk := by
    change f.sh.template.map.symm (f.unit p)∈triangle ↔ _
    exact (templateDisk _ _).trans ((squareFrame _ (sideLengths hk s) _).trans
      ((frameBox_eq hk s (encode p)).symm.trans (box_iff ..)))
  have base (p : Space) : d.map p∈baseArc ↔ p∈strand s l f.sh.forwardOld :=
    (templateBase _ _).trans (normalizedFace hk s _ p)
  have roof' (p : Space) : d.map p∈roofArc ↔ p∈strand s l (!f.sh.forwardOld) :=
    (templateRoof _ _).trans (normalizedFace hk s _ p)
  have clear (p : Space) (hr : p∈carriers L) (ht : d.map p∈triangle) : |(d.map p).1|=1 := by
    have hit : p∈rectangle (s.cut l).disk ∩ remaining s l := ⟨(disk p).mp ht,hL ▸ hr⟩
    have meets := actualClosedDisk hk s
    dsimp only at meets
    rw [meets] at hit
    have both (o : Bool) : p∈strand s l o := by
      apply (strandWall hk s o p).mpr
      obtain ⟨ha,hb⟩ := tipWalls hk s o
      rcases hit with h|h
      · rwa [(encode_iff ..).mpr h]
      · change p=point (s.cut l).tips.b at h; rwa [(encode_iff ..).mpr h]
    obtain ⟨_,hy,_⟩ := (base p).mpr (both _)
    obtain ⟨_,hv,_⟩ := (roof' p).mpr (both _)
    linarith
  obtain ⟨H⟩ := chartMove d L clear
  have baseSet : d.map ⁻¹' baseArc = strand s l f.sh.forwardOld := Set.ext base
  have roofSet : d.map ⁻¹' roofArc = strand s l (!f.sh.forwardOld) := Set.ext roof'
  rw [hL,baseSet,roofSet] at H
  cases e : f.sh.forwardOld
  · rw [e] at H; exact ⟨H.flip⟩
  · rw [e] at H; exact ⟨H⟩

def poly (E : List Edge) : Set Space := {p | ∃e∈E,p∈line e}
def static (l : Layout) : Set Space := {p | ∃e,core l.n e ∧ p∈line e}
def diagram (b : Branch) (l : Layout) (a : Stage) :=
  static l ∪ poly (one b l a.one) ∪ poly (two b l a.two)
theorem polyAppend (a b : List Edge) : poly (a++b)=poly a ∪ poly b := by
  ext p; simp only [poly,mem_ofPred_eq,List.mem_append,mem_union]; aesop
theorem restSet (s : Move) (l : Layout) :
    remaining s l = static l ∪ poly (fixedReturn s l (s.cut l).src ++ (s.cut l).pre ++ (s.cut l).post) := by
  ext p; simp only [remaining,static,poly,rest,mem_ofPred_eq,mem_union]; aesop
theorem stageParts (s : Move) (l : Layout) (a : Stage) :
    diagram s.branch l a=static l ∪ poly (fixedReturn s l a) ∪ poly (active s l a) := by
  cases h : (s.cut l).first <;> simp [diagram,fixedReturn,active,h,Set.union_assoc,Set.union_comm,Set.union_left_comm]
theorem scenePair (s : Move) (l : Layout) :
    diagram s.branch l (s.cut l).src=remaining s l ∪ strand s l true ∧
    diagram s.branch l (s.cut l).dst=remaining s l ∪ strand s l false := by
  have strandPoly (o : Bool) : strand s l o=poly (pathEdges s l o) := rfl
  obtain ⟨old,new,fixed⟩ := exactEdit s l
  constructor
  · rw [stageParts,restSet,old]; simp only [strandPoly,pathEdges,↓reduceIte,Bool.false_eq_true,polyAppend]; ac_rfl
  · rw [stageParts,restSet,new,←fixed]; simp only [strandPoly,pathEdges,↓reduceIte,Bool.false_eq_true,polyAppend]; ac_rfl
theorem stageMove {k : ℤ} (hk : 1≤k) (s : Move) :
    let l := layout k s.branch
    Nonempty (RelMove (static l) (diagram s.branch l (s.cut l).src) (diagram s.branch l (s.cut l).dst)) := by
  let l := layout k s.branch
  obtain ⟨h⟩ := relativeDiskMove hk s
  obtain ⟨a,b⟩ := scenePair s l
  refine ⟨{h with fixed := fun t p hp=>h.fixed t p (by rw [restSet]; exact Or.inl hp),finish := ?_}⟩
  rw [a,b]; exact h.fixedUnion

theorem allReturns {k : ℤ} (hk : 1≤k) (b : Branch) :
    let l := layout k b
    Nonempty (RelMove (static l) (diagram b l ⟨.original,.original⟩)
      (diagram b l ⟨if b=.plus then .finished else .displaced,.finished⟩)) := by
  cases b
  · obtain ⟨h1⟩ := stageMove hk .plusLiftTwo
    obtain ⟨h2⟩ := stageMove hk .plusExtendTwo
    obtain ⟨h3⟩ := stageMove hk .plusCollarTwo
    obtain ⟨h4⟩ := stageMove hk .plusLiftOne
    obtain ⟨h5⟩ := stageMove hk .plusExtendOne
    obtain ⟨h6⟩ := stageMove hk .plusCollarOne
    obtain ⟨h7⟩ := stageMove hk .plusFloor
    obtain ⟨h8⟩ := stageMove hk .plusCeiling
    exact ⟨(((((((h1.comp h2).comp h3).comp h4).comp h5).comp h6).comp h7).comp h8)⟩
  · obtain ⟨h1⟩ := stageMove hk .minusLiftOne
    obtain ⟨h2⟩ := stageMove hk .minusExtendOne
    obtain ⟨h3⟩ := stageMove hk .minusCollarOne
    obtain ⟨h4⟩ := stageMove hk .minusLiftTwo
    obtain ⟨h5⟩ := stageMove hk .minusExtendTwo
    obtain ⟨h6⟩ := stageMove hk .minusCollarTwo
    obtain ⟨h7⟩ := stageMove hk .minusFloor
    exact ⟨((((((h1.comp h2).comp h3).comp h4).comp h5).comp h6).comp h7)⟩

theorem initialDiagram {k : ℤ} (hk : 1≤k) (b : Branch) :
    let l := layout k b
    Set.range (embed l.n.toNat) = diagram b l ⟨.original,.original⟩ := by
  ext p
  have h := initialRange hk b p
  dsimp only at h; rw [h]
  simp only [diagram,initial,static,poly,mem_union,mem_ofPred_eq,List.mem_append]
  aesop
/-- The composite starts on the image of the explicit closed grid embedding. -/
theorem lemma31 {k : ℤ} (hk : 1≤k) (b : Branch) :
    let l := layout k b
    Topology.IsClosedEmbedding (embed l.n.toNat) ∧
    Nonempty (RelMove (static l) (Set.range (embed l.n.toNat))
      (diagram b l ⟨if b=.plus then .finished else .displaced,.finished⟩)) := by
  dsimp only
  constructor
  · apply embeddedGrid
    cases b <;> simp [layout] <;> omega
  · have eq := initialDiagram hk b
    dsimp only at eq; rw [eq]; exact allReturns hk b
end
end ReturnGrid
