import PolygonEdges
namespace PetalProjection
open ReturnGrid
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
def insideOverlap (a b c d : Int) := min a b < max c d ∧ min c d < max a b
def parallelOverlap (e f : Edge) :=
  (e.a.x=e.b.x ∧ f.a.x=f.b.x ∧ e.a.x=f.a.x ∧ insideOverlap e.a.y e.b.y f.a.y f.b.y) ∨
  (e.a.y=e.b.y ∧ f.a.y=f.b.y ∧ e.a.y=f.a.y ∧ insideOverlap e.a.x e.b.x f.a.x f.b.x)
def ParallelFacts (b : Branch) (l : Layout) (i j : Tag) :=
  parallelOverlap (edge b l i) (edge b l j) → i=j
local macro "parallelArith" : tactic => `(tactic|
  (simp (disch := omega) [parallelOverlap,insideOverlap,edge,valid,layout,Layout.u,Layout.top,Layout.X,Layout.Y,col] at *
   repeat' first | (solve | omega) | split at *
   all_goals omega))
private theorem facts_av {k : Int} (hk : 1≤k) (b : Branch) (s : Int) (j : Tag)
    (hi : valid b (layout k b) (.av s)) (hj : valid b (layout k b) j) : ParallelFacts b (layout k b) (.av s) j := by
  cases j <;> cases b <;> (as_aux_lemma => dsimp only [ParallelFacts]; parallelArith)
private theorem facts_ah {k : Int} (hk : 1≤k) (b : Branch) (s : Int) (j : Tag)
    (hi : valid b (layout k b) (.ah s)) (hj : valid b (layout k b) j) : ParallelFacts b (layout k b) (.ah s) j := by
  cases j <;> cases b <;> (as_aux_lemma => dsimp only [ParallelFacts]; parallelArith)
private theorem facts_topOld {k : Int} (hk : 1≤k) (b : Branch) (j : Tag)
    (hi : valid b (layout k b) .topOld) (hj : valid b (layout k b) j) : ParallelFacts b (layout k b) .topOld j := by
  cases j <;> cases b <;> (as_aux_lemma => dsimp only [ParallelFacts]; parallelArith)
private theorem facts_topArm {k : Int} (hk : 1≤k) (b : Branch) (j : Tag)
    (hi : valid b (layout k b) .topArm) (hj : valid b (layout k b) j) : ParallelFacts b (layout k b) .topArm j := by
  cases j <;> cases b <;> (as_aux_lemma => dsimp only [ParallelFacts]; parallelArith)
private theorem facts_outerOne {k : Int} (hk : 1≤k) (b : Branch) (j : Tag)
    (hi : valid b (layout k b) .outerOne) (hj : valid b (layout k b) j) : ParallelFacts b (layout k b) .outerOne j := by
  cases j <;> cases b <;> (as_aux_lemma => dsimp only [ParallelFacts]; parallelArith)
private theorem facts_toeOne {k : Int} (hk : 1≤k) (b : Branch) (j : Tag)
    (hi : valid b (layout k b) .toeOne) (hj : valid b (layout k b) j) : ParallelFacts b (layout k b) .toeOne j := by
  cases j <;> cases b <;> (as_aux_lemma => dsimp only [ParallelFacts]; parallelArith)
private theorem facts_lowerArm {k : Int} (hk : 1≤k) (b : Branch) (j : Tag)
    (hi : valid b (layout k b) .lowerArm) (hj : valid b (layout k b) j) : ParallelFacts b (layout k b) .lowerArm j := by
  cases j <;> cases b <;> (as_aux_lemma => dsimp only [ParallelFacts]; parallelArith)
private theorem facts_neckOne {k : Int} (hk : 1≤k) (b : Branch) (j : Tag)
    (hi : valid b (layout k b) .neckOne) (hj : valid b (layout k b) j) : ParallelFacts b (layout k b) .neckOne j := by
  cases j <;> cases b <;> (as_aux_lemma => dsimp only [ParallelFacts]; parallelArith)
private theorem facts_bh {k : Int} (hk : 1≤k) (b : Branch) (s : Int) (j : Tag)
    (hi : valid b (layout k b) (.bh s)) (hj : valid b (layout k b) j) : ParallelFacts b (layout k b) (.bh s) j := by
  cases j <;> cases b <;> (as_aux_lemma => dsimp only [ParallelFacts]; parallelArith)
private theorem facts_bv {k : Int} (hk : 1≤k) (b : Branch) (s : Int) (j : Tag)
    (hi : valid b (layout k b) (.bv s)) (hj : valid b (layout k b) j) : ParallelFacts b (layout k b) (.bv s) j := by
  cases j <;> cases b <;> (as_aux_lemma => dsimp only [ParallelFacts]; parallelArith)
private theorem facts_neckTwo {k : Int} (hk : 1≤k) (b : Branch) (j : Tag)
    (hi : valid b (layout k b) .neckTwo) (hj : valid b (layout k b) j) : ParallelFacts b (layout k b) .neckTwo j := by
  cases j <;> cases b <;> (as_aux_lemma => dsimp only [ParallelFacts]; parallelArith)
private theorem facts_upperArm {k : Int} (hk : 1≤k) (b : Branch) (j : Tag)
    (hi : valid b (layout k b) .upperArm) (hj : valid b (layout k b) j) : ParallelFacts b (layout k b) .upperArm j := by
  cases j <;> cases b <;> (as_aux_lemma => dsimp only [ParallelFacts]; parallelArith)
private theorem facts_toeTwo {k : Int} (hk : 1≤k) (b : Branch) (j : Tag)
    (hi : valid b (layout k b) .toeTwo) (hj : valid b (layout k b) j) : ParallelFacts b (layout k b) .toeTwo j := by
  cases j <;> cases b <;> (as_aux_lemma => dsimp only [ParallelFacts]; parallelArith)
private theorem facts_outerTwo {k : Int} (hk : 1≤k) (b : Branch) (j : Tag)
    (hi : valid b (layout k b) .outerTwo) (hj : valid b (layout k b) j) : ParallelFacts b (layout k b) .outerTwo j := by
  cases j <;> cases b <;> (as_aux_lemma => dsimp only [ParallelFacts]; parallelArith)
private theorem facts_floorRight {k : Int} (hk : 1≤k) (b : Branch) (j : Tag)
    (hi : valid b (layout k b) .floorRight) (hj : valid b (layout k b) j) : ParallelFacts b (layout k b) .floorRight j := by
  cases j <;> cases b <;> (as_aux_lemma => dsimp only [ParallelFacts]; parallelArith)
private theorem facts_floorLeft {k : Int} (hk : 1≤k) (b : Branch) (j : Tag)
    (hi : valid b (layout k b) .floorLeft) (hj : valid b (layout k b) j) : ParallelFacts b (layout k b) .floorLeft j := by
  cases j <;> cases b <;> (as_aux_lemma => dsimp only [ParallelFacts]; parallelArith)
theorem parallelFacts {k : Int} (hk : 1≤k) (b : Branch) (i j : Tag)
    (hi : valid b (layout k b) i) (hj : valid b (layout k b) j) : ParallelFacts b (layout k b) i j := by
  cases i with
  | av s => exact facts_av hk b s j hi hj
  | ah s => exact facts_ah hk b s j hi hj
  | topOld => exact facts_topOld hk b j hi hj
  | topArm => exact facts_topArm hk b j hi hj
  | outerOne => exact facts_outerOne hk b j hi hj
  | toeOne => exact facts_toeOne hk b j hi hj
  | lowerArm => exact facts_lowerArm hk b j hi hj
  | neckOne => exact facts_neckOne hk b j hi hj
  | bh s => exact facts_bh hk b s j hi hj
  | bv s => exact facts_bv hk b s j hi hj
  | neckTwo => exact facts_neckTwo hk b j hi hj
  | upperArm => exact facts_upperArm hk b j hi hj
  | toeTwo => exact facts_toeTwo hk b j hi hj
  | outerTwo => exact facts_outerTwo hk b j hi hj
  | floorRight => exact facts_floorRight hk b j hi hj
  | floorLeft => exact facts_floorLeft hk b j hi hj
end PetalProjection
