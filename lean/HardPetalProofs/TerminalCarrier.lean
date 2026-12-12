import TerminalEdges
import LocalBoxes
import Checked
namespace PetalProjection
open ReturnGrid Set
theorem piecesAligned {k : ℤ} (hk : 1≤k) (b : Branch) (i : Tag) (hi : valid b (layout k b) i)
    {e : Edge} (he : e∈pieces b (layout k b) i) : axisAligned e := by
  have vis : axisAligned (edge b (layout k b) i) := by
    rcases axial hk b i hi with ⟨z,h|h⟩
    · exact Or.inr (Or.inl ⟨h.1,z⟩)
    · exact Or.inr (Or.inr ⟨h.1,z⟩)
  have lift (p : Pt) (a c : ℤ) : axisAligned (liftEdge p a c) := Or.inl ⟨rfl,rfl⟩
  cases i <;> simp only [pieces,List.mem_cons,List.not_mem_nil,or_false] at he <;>
    (try split at he) <;> (try simp only [List.mem_cons,List.not_mem_nil,or_false] at he) <;>
    repeat' first | (rcases he with rfl|he) | (subst e; first | exact vis | apply lift)
  all_goals first | exact vis | apply lift | contradiction
theorem terminalCarrier {k : ℤ} (hk : 1≤k) (b : Branch) (p : Space) :
    let l := layout k b
    p∈diagram b l (finalStage b) ↔
      ∃i,valid b l i ∧ (p∈rectangle (edge b l i) ∨ p∈rectangle (spacer b l i)) := by
  let l := layout k b
  have raw : p∈diagram b l (finalStage b) ↔ ∃e,terminal b l e ∧ p∈line e := by
    simp only [diagram,static,poly,mem_union,mem_ofPred_eq,terminal,List.mem_append,lastStage,finalStage]; aesop
  dsimp only
  rw [raw]
  constructor
  · rintro ⟨e,he,hp⟩
    obtain ⟨i,hi,hr⟩ := coverRaw hk b e he
    have g := (piecesBox hk b i hi (encode p)).mp ⟨e,hr,(box_iff e p).mpr (inBox_of_segment e hp)⟩
    exact ⟨i,hi,g.imp (box_iff _ _).mp (box_iff _ _).mp⟩
  · rintro ⟨i,hi,g⟩
    obtain ⟨e,he,hp⟩ := (piecesBox hk b i hi (encode p)).mpr (g.imp (box_iff _ _).mpr (box_iff _ _).mpr)
    exact ⟨e,pieceRaw hk b i hi e he,(axisBox (piecesAligned hk b i hi he) p).mpr ((box_iff _ _).mp hp)⟩
def proj (p : Space) : Plane := (p.1,p.2.1)
theorem spacerShadow {k : ℤ} (hk : 1≤k) (b : Branch) (i : Tag) (hi : valid b (layout k b) i)
    {p : Space} (hp : p∈rectangle (spacer b (layout k b) i)) :
    proj p = (((edge b (layout k b) i).a.x:ℝ),((edge b (layout k b) i).a.y:ℝ)) := by
  have h := (neighbors hk b i hi).2.2.2.2
  have x := congrArg Prod.fst h; have y := congrArg Prod.snd h
  have xs := hp.1; have ys := hp.2.1
  simp only [spacer,xy,coordBetween] at x y xs ys
  rw [x] at xs; rw [y] at ys
  exact Prod.ext (by rcases xs with a|a <;> exact le_antisymm a.2 a.1) (by rcases ys with a|a <;> exact le_antisymm a.2 a.1)
end PetalProjection
