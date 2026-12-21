import StrandFrame

namespace HardPetal.Strand
open AmbientTriangle Vertical Warp Set
noncomputable section
variable {N D i j k : ℕ} {A B : Set V}

open Grid Chords
variable {b : Bool} {m : ℕ} (l : Shape N D m b)

theorem next_row (h : i<N) :
    (frame l).c (i+D)=(Grid.finish (stride N D) (past N D i) : ℝ) := by
  have t := l.bounds.2.2.1
  change (Grid.row _ _ : ℝ)=_
  rw [Grid.finish,l.end_col (show past N D i<N from Nat.mod_lt _ (by omega)),
    ahead t h,past_step t,Nat.mod_eq_of_lt h]

include l in
theorem stationary (_h : i<N) (u : i<j) (v : j< i+D) :
    Grid.row (stride N D) (past N D j) ∈ lanes (stride N D) (past N D i) := by
  have := l.bounds
  apply List.mem_map.mpr
  refine ⟨_,?_,rfl⟩
  rw [(l.band (show past N D i<N from Nat.mod_lt _ (by omega))).mem_iff,mem_off]
  refine ⟨j-i,by omega,by omega,?_⟩
  unfold past
  rw [Nat.mod_add_mod]
  congr 1
  omega

theorem pattern (h : i<N) {x : ℝ} (k : x∈(frame l).others i) :
    ((x<(frame l).c i ∧ (frame l).c (i+D)<x) ↔
      b=true ∧ desc (stride N D) (past N D i)=true) ∧
    (((frame l).c i<x ∧ x<(frame l).c (i+D)) ↔
      b=false ∧ desc (stride N D) (past N D i)=false) := by
  have := l.bounds
  obtain ⟨j,u,v,rfl⟩ := (frame l).other_at.mp k
  have r := l.ranges (show past N D i<N from Nat.mod_lt _ (by omega)) (stationary l h u v)
  rw [next_row l h]
  simp only [frame,Nat.cast_lt]
  exact ⟨r.1,r.2.1⟩

def trace : Trace (frame l) where
  signed i := if desc (stride N D) (past N D i)=b then some b else none
  ok := by
    intro i h
    dsimp only
    by_cases e : desc (stride N D) (past N D i)=b
    · rw [ite_eq_left e]
      intro x k
      have ⟨p,q⟩ := pattern l h k
      cases b <;> grind
    · rw [ite_eq_right e]
      intro x k
      have ⟨p,q⟩ := pattern l h k
      have ⟨w,t⟩ := (frame l).different h k
      constructor
      · intro a
        by_contra! z
        obtain ⟨u,v⟩ := p.mp ⟨a,lt_of_le_of_ne z t⟩
        exact e (v.trans u.symm)
      intro a
      by_contra! z
      obtain ⟨u,v⟩ := q.mp ⟨lt_of_le_of_ne z w,a⟩
      exact e (v.trans u.symm)

theorem reading : (trace l).word = List.replicate (turns D m b) b := by
  let k (i : ℕ) := desc (stride N D) i == b
  have perm := (past_perm l.bounds.2.2.1).trans l.scan_perm.symm
  have c : (List.range N).countP (k ∘ past N D)=turns D m b := by
    rw [←List.countP_map,perm.countP_eq]
    exact l.count
  rw [Trace.word,←c]
  apply Linear.spell
  intro i _
  simp [k,trace]

theorem agrees : (trace l).word.flatMap (delta D)=Grid.read (stride N D) := by
  rw [reading,l.reading,power,List.flatMap_def,List.map_replicate]

end
end HardPetal.Strand
