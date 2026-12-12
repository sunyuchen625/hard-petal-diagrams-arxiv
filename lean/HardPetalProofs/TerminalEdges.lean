import PolygonEdges
namespace PetalProjection
open ReturnGrid
def lastStage (b : Branch) : Stage := ⟨if b=.plus then .finished else .displaced,.finished⟩
def terminal (b : Branch) (l : Layout) (e : Edge) :=
  core l.n e ∨ e∈one b l (lastStage b).one ++ two b l (lastStage b).two
def liftEdge (p : Pt) (a b : Int) : Edge := ⟨⟨p.x,p.y,a⟩,⟨p.x,p.y,b⟩⟩
def pieces (b : Branch) (l : Layout) (i : Tag) : List Edge :=
  let e := edge b l i
  let z := liftEdge e.a
  e :: match i with
  | .av _ | .bv _ => [z 0 1]
  | .ah _ | .topOld => [z 1 0]
  | .topArm => if b=.plus then [z 1 l.h] else [z 0 1,z 1 l.h]
  | .bh j => if j=0 then [z l.h 1,z 1 0] else [z 1 0]
  | .neckTwo => [z 0 1,z 1 l.g]
  | .floorRight => [z l.g 0]
  | _ => []
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
local macro "geom" : tactic => `(tactic|
  (simp (disch := omega) [ite_eq_left,ite_eq_right, *,pieces,spacer,edge,prev,valid,bt,dbl,inBox,liftEdge,layout,lastStage,one,two,edges,Layout.u,Layout.top,Layout.X,Layout.Y,col] at *
   repeat' first | (solve | omega) | split at *
   all_goals omega))

theorem piecesBox {k : Int} (hk : 1≤k) (b : Branch) (i : Tag) (hi : valid b (layout k b) i) (q : Pt) :
    let l := layout k b
    (∃e∈pieces b l i,inBox e q) ↔ inBox (edge b l i) q ∨ inBox (spacer b l i) q := by
  cases q
  cases i <;> cases b <;> (as_aux_lemma =>
    first | (rename_i j; by_cases h : j=0 <;> geom) | geom)

theorem coverRaw {k : Int} (hk : 1≤k) (b : Branch) (e : Edge) (he : terminal b (layout k b) e) :
    let l := layout k b
    ∃i, valid b l i ∧ e∈pieces b l i := by
  let l := layout k b
  change core l.n e ∨ _ at he
  rcases he with (⟨j,hj,hn,rfl|rfl|⟨hh,rfl|rfl⟩⟩|rfl|⟨j,hj,hn,rfl|rfl|rfl|rfl⟩)|he
  · refine ⟨.av j,?_⟩; cases b <;> (as_aux_lemma => dsimp [l] at *; geom)
  · refine ⟨.av j,?_⟩; cases b <;> (as_aux_lemma => dsimp [l] at *; geom)
  · refine ⟨.ah j,?_⟩; cases b <;> (as_aux_lemma => dsimp [l] at *; geom)
  · refine ⟨.ah j,?_⟩; cases b <;> (as_aux_lemma => dsimp [l] at *; geom)
  · refine ⟨.bh 0,?_⟩; cases b <;> (as_aux_lemma => dsimp [l] at *; geom)
  · refine ⟨.bv j,?_⟩; cases b <;> (as_aux_lemma => dsimp [l] at *; geom)
  · refine ⟨.bv j,?_⟩; cases b <;> (as_aux_lemma => dsimp [l] at *; geom)
  · refine ⟨.bh (j+1),?_⟩; cases b <;> (as_aux_lemma => dsimp [l] at *; geom)
  · refine ⟨.bh (j+1),?_⟩; cases b <;> (as_aux_lemma => dsimp [l] at *; geom)
  · cases b
    · simp only [lastStage,one,two,edges,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,reduceCtorEq,↓reduceIte] at he
      rcases he with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)|(rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
      · exact ⟨.topArm,by geom⟩
      · exact ⟨.topArm,by geom⟩
      · exact ⟨.outerOne,by geom⟩
      · exact ⟨.toeOne,by geom⟩
      · exact ⟨.lowerArm,by geom⟩
      · exact ⟨.neckOne,by geom⟩
      · exact ⟨.bh 0,by geom⟩
      · exact ⟨.bh 0,by geom⟩
      · exact ⟨.neckTwo,by geom⟩
      · exact ⟨.neckTwo,by geom⟩
      · exact ⟨.neckTwo,by geom⟩
      · exact ⟨.upperArm,by geom⟩
      · exact ⟨.toeTwo,by geom⟩
      · exact ⟨.outerTwo,by geom⟩
      · exact ⟨.floorRight,by geom⟩
      · exact ⟨.floorRight,by geom⟩
      · exact ⟨.floorLeft,by geom⟩
    · simp only [lastStage,one,two,edges,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,reduceCtorEq,↓reduceIte] at he
      rcases he with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)|(rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
      · exact ⟨.topOld,by geom⟩
      · exact ⟨.topOld,by geom⟩
      · exact ⟨.topArm,by geom⟩
      · exact ⟨.topArm,by geom⟩
      · exact ⟨.topArm,by geom⟩
      · exact ⟨.outerOne,by geom⟩
      · exact ⟨.toeOne,by geom⟩
      · exact ⟨.lowerArm,by geom⟩
      · exact ⟨.neckOne,by geom⟩
      · exact ⟨.bh 0,by geom⟩
      · exact ⟨.bh 0,by geom⟩
      · exact ⟨.neckTwo,by geom⟩
      · exact ⟨.neckTwo,by geom⟩
      · exact ⟨.neckTwo,by geom⟩
      · exact ⟨.upperArm,by geom⟩
      · exact ⟨.toeTwo,by geom⟩
      · exact ⟨.outerTwo,by geom⟩
      · exact ⟨.floorRight,by geom⟩
      · exact ⟨.floorRight,by geom⟩
      · exact ⟨.floorLeft,by geom⟩

local macro "finishPiece" : tactic => `(tactic|
  (simp (disch := omega) [ite_eq_left,ite_eq_right, *,edge,prev,valid,liftEdge,layout,lastStage,
     one,two,edges,Layout.u,Layout.top,Layout.X,Layout.Y,col,Edge.mk.injEq,Pt.mk.injEq] at *
   all_goals (repeat' first | (solve | omega) | split at *) <;> omega))

theorem pieceRaw {k : Int} (hk : 1≤k) (b : Branch) (i : Tag) (hi : valid b (layout k b) i) (e : Edge)
    (he : e∈pieces b (layout k b) i) : terminal b (layout k b) e := by
  cases i with
  | av j =>
    cases b
    · simp only [pieces,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false,reduceCtorEq] at he
      rcases he with rfl|rfl
      · left; left; refine ⟨j,hi.1,by have h:=hi.2; omega,?_⟩; finishPiece
      · left; left; refine ⟨j,hi.1,by have h:=hi.2; omega,?_⟩; finishPiece
    · simp only [pieces,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false,reduceCtorEq] at he
      rcases he with rfl|rfl
      · left; left; refine ⟨j,hi.1,by have h:=hi.2; omega,?_⟩; finishPiece
      · left; left; refine ⟨j,hi.1,by have h:=hi.2; omega,?_⟩; finishPiece
  | ah j =>
    cases b
    · simp only [pieces,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false,reduceCtorEq] at he
      rcases he with rfl|rfl
      · left; left; refine ⟨j,hi.1,by have h:=hi.2; omega,?_⟩; finishPiece
      · left; left; refine ⟨j,hi.1,by have h:=hi.2; omega,?_⟩; finishPiece
    · simp only [pieces,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false,reduceCtorEq] at he
      rcases he with rfl|rfl
      · left; left; refine ⟨j,hi.1,by have h:=hi.2; omega,?_⟩; finishPiece
      · left; left; refine ⟨j,hi.1,by have h:=hi.2; omega,?_⟩; finishPiece
  | bv j =>
    cases b
    · simp only [pieces,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false,reduceCtorEq] at he
      rcases he with rfl|rfl
      · left; right; right; refine ⟨j,hi.1,hi.2,?_⟩; finishPiece
      · left; right; right; refine ⟨j,hi.1,hi.2,?_⟩; finishPiece
    · simp only [pieces,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false,reduceCtorEq] at he
      rcases he with rfl|rfl
      · left; right; right; refine ⟨j,hi.1,hi.2,?_⟩; finishPiece
      · left; right; right; refine ⟨j,hi.1,hi.2,?_⟩; finishPiece
  | topOld =>
    cases b
    · simp only [pieces,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false,reduceCtorEq] at he
      rcases he with rfl|rfl
      · right; finishPiece
      · right; finishPiece
    · simp only [pieces,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false,reduceCtorEq] at he
      rcases he with rfl|rfl
      · right; finishPiece
      · right; finishPiece
  | topArm =>
    cases b
    · simp only [pieces,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false,reduceCtorEq] at he
      rcases he with rfl|rfl
      · right; finishPiece
      · right; finishPiece
    · simp only [pieces,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false,reduceCtorEq] at he
      rcases he with rfl|rfl|rfl
      · right; finishPiece
      · right; finishPiece
      · right; finishPiece
  | outerOne =>
    cases b
    · simp only [pieces,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false,reduceCtorEq] at he
      rcases he with rfl
      right; finishPiece
    · simp only [pieces,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false,reduceCtorEq] at he
      rcases he with rfl
      right; finishPiece
  | toeOne =>
    cases b
    · simp only [pieces,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false,reduceCtorEq] at he
      rcases he with rfl
      right; finishPiece
    · simp only [pieces,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false,reduceCtorEq] at he
      rcases he with rfl
      right; finishPiece
  | lowerArm =>
    cases b
    · simp only [pieces,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false,reduceCtorEq] at he
      rcases he with rfl
      right; finishPiece
    · simp only [pieces,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false,reduceCtorEq] at he
      rcases he with rfl
      right; finishPiece
  | neckOne =>
    cases b
    · simp only [pieces,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false,reduceCtorEq] at he
      rcases he with rfl
      right; finishPiece
    · simp only [pieces,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false,reduceCtorEq] at he
      rcases he with rfl
      right; finishPiece
  | neckTwo =>
    cases b
    · simp only [pieces,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false,reduceCtorEq] at he
      rcases he with rfl|rfl|rfl
      · right; finishPiece
      · right; finishPiece
      · right; finishPiece
    · simp only [pieces,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false,reduceCtorEq] at he
      rcases he with rfl|rfl|rfl
      · right; finishPiece
      · right; finishPiece
      · right; finishPiece
  | upperArm =>
    cases b
    · simp only [pieces,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false,reduceCtorEq] at he
      rcases he with rfl
      right; finishPiece
    · simp only [pieces,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false,reduceCtorEq] at he
      rcases he with rfl
      right; finishPiece
  | toeTwo =>
    cases b
    · simp only [pieces,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false,reduceCtorEq] at he
      rcases he with rfl
      right; finishPiece
    · simp only [pieces,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false,reduceCtorEq] at he
      rcases he with rfl
      right; finishPiece
  | outerTwo =>
    cases b
    · simp only [pieces,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false,reduceCtorEq] at he
      rcases he with rfl
      right; finishPiece
    · simp only [pieces,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false,reduceCtorEq] at he
      rcases he with rfl
      right; finishPiece
  | floorRight =>
    cases b
    · simp only [pieces,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false,reduceCtorEq] at he
      rcases he with rfl|rfl
      · right; finishPiece
      · right; finishPiece
    · simp only [pieces,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false,reduceCtorEq] at he
      rcases he with rfl|rfl
      · right; finishPiece
      · right; finishPiece
  | floorLeft =>
    cases b
    · simp only [pieces,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false,reduceCtorEq] at he
      rcases he with rfl
      right; finishPiece
    · simp only [pieces,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false,reduceCtorEq] at he
      rcases he with rfl
      right; finishPiece
  | bh j =>
    cases b
    · by_cases h : j=0
      · subst j
        simp only [pieces,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false,reduceCtorEq] at he
        rcases he with rfl|rfl|rfl
        · left; right; left; finishPiece
        · right; finishPiece
        · right; finishPiece
      · simp only [pieces,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false,h] at he
        rcases he with rfl|rfl
        · left; right; right; refine ⟨j-1,by have a:=hi.1; omega,by have a:=hi.2; omega,?_⟩; finishPiece
        · left; right; right; refine ⟨j-1,by have a:=hi.1; omega,by have a:=hi.2; omega,?_⟩; finishPiece
    · by_cases h : j=0
      · subst j
        simp only [pieces,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false,reduceCtorEq] at he
        rcases he with rfl|rfl|rfl
        · left; right; left; finishPiece
        · right; finishPiece
        · right; finishPiece
      · simp only [pieces,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false,h] at he
        rcases he with rfl|rfl
        · left; right; right; refine ⟨j-1,by have a:=hi.1; omega,by have a:=hi.2; omega,?_⟩; finishPiece
        · left; right; right; refine ⟨j-1,by have a:=hi.1; omega,by have a:=hi.2; omega,?_⟩; finishPiece
end PetalProjection
