import OriginalGrid
namespace ReturnGrid
set_option linter.unusedSimpArgs false
def initial (k : Int) (b : Branch) (e : Edge) :=
  let l := layout k b
  core l.n e ∨ e∈one b l .original ++ two b l .original
def gridSet (n : Int) (e : Edge) := ∃j, 0≤j ∧ j≤2*n ∧ ∃i, e=gridEdge n j i
local macro "caseSolve" : tactic => `(tactic|
  (simp [layout,Move.branch,one,two,edges,Layout.u,Layout.top,gridEdge,next,row,col] at *
   repeat' first | (solve | omega) | (split at * <;> simp_all (config := {failIfUnchanged := false}) only [Edge.mk.injEq,Pt.mk.injEq,Prod.mk.injEq,reduceCtorEq,and_true,true_and,and_false,false_and])
   all_goals omega))
theorem fromGrid {k : Int} (hk : 1≤k) (b : Branch) {e : Edge} (he : gridSet (layout k b).n e) :
    initial k b e := by
  obtain ⟨j,hj,hm,i,rfl⟩ := he
  let n := (layout k b).n
  change j≤2*n at hm
  change core n _ ∨ _ at ⊢
  by_cases h : j<n ∧ j+1<n
  · left; left; refine ⟨j,hj,h.1,?_⟩
    cases i
    · left; cases b <;> (as_aux_lemma => dsimp [n] at *; caseSolve)
    · right; left; cases b <;> (as_aux_lemma => dsimp [n] at *; caseSolve)
    · right; right; exact ⟨h.2,Or.inl (by cases b <;> (as_aux_lemma => dsimp [n] at *; caseSolve))⟩
    · right; right; exact ⟨h.2,Or.inr (by cases b <;> (as_aux_lemma => dsimp [n] at *; caseSolve))⟩
  by_cases h₁ : j=n-1
  · cases i
    · left; left; refine ⟨j,hj,by omega,Or.inl ?_⟩; cases b <;> (as_aux_lemma => dsimp [n] at *; caseSolve)
    · left; left; refine ⟨j,hj,by omega,Or.inr (Or.inl ?_)⟩; cases b <;> (as_aux_lemma => dsimp [n] at *; caseSolve)
    · right; cases b <;> (as_aux_lemma => dsimp [n] at *; caseSolve)
    · right; cases b <;> (as_aux_lemma => dsimp [n] at *; caseSolve)
  by_cases h₂ : j=n
  · cases i
    · right; cases b <;> (as_aux_lemma => dsimp [n] at *; caseSolve)
    · right; cases b <;> (as_aux_lemma => dsimp [n] at *; caseSolve)
    · right; cases b <;> (as_aux_lemma => dsimp [n] at *; caseSolve)
    · left; right; left; cases b <;> (as_aux_lemma => dsimp [n] at *; caseSolve)
  by_cases h₃ : j=2*n
  · right; cases i <;> cases b <;> (as_aux_lemma => dsimp [n] at *; caseSolve)
  · left; right; right; refine ⟨j-n-1,by omega,by omega,?_⟩
    cases i
    · left; cases b <;> (as_aux_lemma => dsimp [n] at *; caseSolve)
    · right; left; cases b <;> (as_aux_lemma => dsimp [n] at *; caseSolve)
    · right; right; left; cases b <;> (as_aux_lemma => dsimp [n] at *; caseSolve)
    · right; right; right; cases b <;> (as_aux_lemma => dsimp [n] at *; caseSolve)
theorem toGrid {k : Int} (hk : 1≤k) (b : Branch) {e : Edge} (he : initial k b e) :
    gridSet (layout k b).n e := by
  let n := (layout k b).n
  change core n e ∨ _ at he
  rcases he with (⟨j,hj,hn,rfl|rfl|⟨hh,rfl|rfl⟩⟩|rfl|⟨j,hj,hn,rfl|rfl|rfl|rfl⟩)|hr
  · refine ⟨j,?_,?_,.up,?_⟩ <;> cases b <;> (as_aux_lemma => dsimp [n] at *; caseSolve)
  · refine ⟨j,?_,?_,.acrossY,?_⟩ <;> cases b <;> (as_aux_lemma => dsimp [n] at *; caseSolve)
  · refine ⟨j,?_,?_,.down,?_⟩ <;> cases b <;> (as_aux_lemma => dsimp [n] at *; caseSolve)
  · refine ⟨j,?_,?_,.acrossX,?_⟩ <;> cases b <;> (as_aux_lemma => dsimp [n] at *; caseSolve)
  · refine ⟨n,?_,?_,.acrossX,?_⟩ <;> cases b <;> (as_aux_lemma => dsimp [n] at *; caseSolve)
  · refine ⟨n+1+j,?_,?_,.up,?_⟩ <;> cases b <;> (as_aux_lemma => dsimp [n] at *; caseSolve)
  · refine ⟨n+1+j,?_,?_,.acrossY,?_⟩ <;> cases b <;> (as_aux_lemma => dsimp [n] at *; caseSolve)
  · refine ⟨n+1+j,?_,?_,.down,?_⟩ <;> cases b <;> (as_aux_lemma => dsimp [n] at *; caseSolve)
  · refine ⟨n+1+j,?_,?_,.acrossX,?_⟩ <;> cases b <;> (as_aux_lemma => dsimp [n] at *; caseSolve)
  · cases b <;> simp [one,two,edges] at hr
    all_goals rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨n-1,?_,?_,.down,?_⟩ <;> (as_aux_lemma => dsimp [n] at *; caseSolve)
    · refine ⟨n-1,?_,?_,.acrossX,?_⟩ <;> (as_aux_lemma => dsimp [n] at *; caseSolve)
    · refine ⟨n,?_,?_,.up,?_⟩ <;> (as_aux_lemma => dsimp [n] at *; caseSolve)
    · refine ⟨n,?_,?_,.acrossY,?_⟩ <;> (as_aux_lemma => dsimp [n] at *; caseSolve)
    · refine ⟨n,?_,?_,.down,?_⟩ <;> (as_aux_lemma => dsimp [n] at *; caseSolve)
    · refine ⟨2*n,?_,?_,.up,?_⟩ <;> (as_aux_lemma => dsimp [n] at *; caseSolve)
    · refine ⟨2*n,?_,?_,.acrossY,?_⟩ <;> (as_aux_lemma => dsimp [n] at *; caseSolve)
    · refine ⟨2*n,?_,?_,.down,?_⟩ <;> (as_aux_lemma => dsimp [n] at *; caseSolve)
    · refine ⟨2*n,?_,?_,.acrossX,?_⟩ <;> (as_aux_lemma => dsimp [n] at *; caseSolve)
    · refine ⟨n-1,?_,?_,.down,?_⟩ <;> (as_aux_lemma => dsimp [n] at *; caseSolve)
    · refine ⟨n-1,?_,?_,.acrossX,?_⟩ <;> (as_aux_lemma => dsimp [n] at *; caseSolve)
    · refine ⟨n,?_,?_,.up,?_⟩ <;> (as_aux_lemma => dsimp [n] at *; caseSolve)
    · refine ⟨n,?_,?_,.acrossY,?_⟩ <;> (as_aux_lemma => dsimp [n] at *; caseSolve)
    · refine ⟨n,?_,?_,.down,?_⟩ <;> (as_aux_lemma => dsimp [n] at *; caseSolve)
    · refine ⟨2*n,?_,?_,.up,?_⟩ <;> (as_aux_lemma => dsimp [n] at *; caseSolve)
    · refine ⟨2*n,?_,?_,.acrossY,?_⟩ <;> (as_aux_lemma => dsimp [n] at *; caseSolve)
    · refine ⟨2*n,?_,?_,.down,?_⟩ <;> (as_aux_lemma => dsimp [n] at *; caseSolve)
    · refine ⟨2*n,?_,?_,.acrossX,?_⟩ <;> (as_aux_lemma => dsimp [n] at *; caseSolve)
theorem initial_iff_grid {k : Int} (hk : 1≤k) (b : Branch) (e : Edge) :
    initial k b e ↔ gridSet (layout k b).n e := ⟨toGrid hk b,fromGrid hk b⟩
end ReturnGrid
