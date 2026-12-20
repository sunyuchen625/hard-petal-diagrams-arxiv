import WarpColumn

namespace HardPetal.Warp
open AmbientTriangle Vertical Set
noncomputable section

open Grid Chords
variable {N m i j : ℕ} {b : Bool}
namespace Linear
variable (l : Linear N m b)

theorem next_row (h : i<N) :
    l.frame.c (i+2)=(Grid.finish (stride N 2) (past N i) : ℝ) := by
  have t := l.big
  change (Grid.row _ _ : ℝ)=_
  rw [Grid.finish,l.rule.end_col (show past N i<N from Nat.mod_lt _ (by omega)),
    ahead t h,past_two t,Nat.mod_eq_of_lt h]

include l in
theorem stationary (_h : i<N) :
    Grid.row (stride N 2) (past N (i+1)) ∈ lanes (stride N 2) (past N i) := by
  have := l.big
  apply List.mem_map.mpr
  refine ⟨_,?_,rfl⟩
  rw [(l.rule.band (show past N i<N from Nat.mod_lt _ (by omega))).mem_iff,mem_off]
  refine ⟨1,by decide,by decide,?_⟩
  unfold past
  rw [Nat.mod_add_mod]
  congr 1
  omega

theorem pattern (h : i<N) :
    ((l.frame.c (i+1)<l.frame.c i ∧ l.frame.c (i+2)<l.frame.c (i+1)) ↔
      b=true ∧ desc (stride N 2) (past N i)=true) ∧
    ((l.frame.c i<l.frame.c (i+1) ∧ l.frame.c (i+1)<l.frame.c (i+2)) ↔
      b=false ∧ desc (stride N 2) (past N i)=false) := by
  have := l.big
  have k := l.rule.ranges (show past N i<N from Nat.mod_lt _ (by omega)) (l.stationary h)
  rw [l.next_row h]
  simp only [frame,Nat.cast_lt]
  exact ⟨k.1,k.2.1⟩

theorem letter (h : i<N) :
    l.frame.signed i=(if desc (stride N 2) (past N i)=b then some b else none) := by
  have ⟨p,q⟩ := l.pattern h
  have ⟨u,v,_⟩ := l.frame.distinct h
  rw [Loom.signed,Loom.here,Loom.other,Loom.lane,Loom.lane]
  cases b <;> grind

theorem spell {α : Type} (f : α → Option Bool) (k : α → Bool) (b : Bool)
    (w : List α) (h : ∀ x∈w, f x = if k x then some b else none) :
    w.filterMap f=List.replicate (w.countP k) b := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.filterMap_cons,List.countP_cons,h a (by simp)]
    have eq := ih (fun i m => h i (by simp [m]))
    cases k a <;> simp [eq,List.replicate_succ]

theorem reading :
    l.frame.word = List.replicate (turns 2 m b) b := by
  let k (i : ℕ) := desc (stride N 2) i == b
  have perm := (past_perm l.big).trans l.rule.scan_perm.symm
  have c : (List.range N).countP (k ∘ past N)=turns 2 m b := by
    rw [←List.countP_map,perm.countP_eq]
    exact l.rule.count
  rw [Loom.word,←c]
  apply spell
  intro i h
  simpa [k] using l.letter (List.mem_range.mp h)

end Linear

end
end HardPetal.Warp
