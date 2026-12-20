import UndoMoves

namespace HardPetal.MedJM
open Chords Block
variable {p q : Word} {B : ℕ}

/-- A legal step reverses within the same cap. A cut and a height
rotation need not be their own inverses. -/
theorem undo (h : IsPetalWord p) (x : p.length≤B) (y : q.length≤B) (e : StepM p q) :
    ReachableBounded B q p := by
  cases e with
  | cyclic k => exact .step _ _ _ y (.cyclic (cyclicEq_symm k)) (.refl _ x)
  | rot => exact reach_recut (inverse_turn h) y
  | sym => exact reach_recut (Block.inverse h (.flip (.refl _))) y
  | tPlus i => exact (script_delete y (undo_insert i)).plain.bounded
  | tMinus d => exact .step _ _ _ y (.tPlus (undo_drop h d)) (.refl _ x)
  | xMove u => exact .step _ _ _ y (.xMove (undo_exchange h u)) (.refl _ x)

theorem backwards (h : IsPetalWord p) (r : ReachableBounded B p q) :
    ReachableBounded B q p := by
  induction r with
  | refl _ u => exact .refl _ u
  | step _ _ _ x e j ih =>
    exact (ih (e.preserves_isPetalWord h)).trans (undo h x j.head_le e)

theorem associated (t : Same p q) : IsPetalWord p ↔ IsPetalWord q := by
  induction t with
  | refl => rfl
  | rel _ _ i => exact ⟨fun h => i.2.preserves_isPetalWord h,fun _ => i.1⟩
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ i j => exact i.trans j

theorem unbounded (t : Same p q) (h : IsPetalWord p) : ∃ B, ReachableBounded B p q := by
  induction t with
  | refl p => exact ⟨p.length,.refl _ le_rfl⟩
  | rel p q i =>
    exact ⟨max p.length q.length,.step _ _ _ (le_max_left ..) i.2 (.refl _ (le_max_right ..))⟩
  | symm _ _ u ih =>
    have f := (associated u).mpr h
    obtain ⟨B,w⟩ := ih f
    exact ⟨B,backwards f w⟩
  | trans _ _ _ _ _ i j =>
    obtain ⟨B,v⟩ := i h
    obtain ⟨D,w⟩ := j (v.preserves_isPetalWord h)
    exact ⟨max B D,(v.mono (le_max_left ..)).trans (w.mono (le_max_right ..))⟩

theorem same_iff (h : IsPetalWord p) : Same p q ↔ ∃ B, ReachableBounded B p q :=
  ⟨fun t => unbounded t h,fun ⟨_,r⟩ => path_same h r⟩

end HardPetal.MedJM
#print axioms HardPetal.MedJM.backwards
#print axioms HardPetal.MedJM.same_iff
