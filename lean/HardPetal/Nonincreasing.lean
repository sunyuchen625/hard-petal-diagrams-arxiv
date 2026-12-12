import HardPetal.Moves

namespace HardPetal

/-- A finite path in which every individual move weakly decreases length. -/
inductive ReachableNonincreasing : Word → Word → Prop
  | refl (p : Word) : ReachableNonincreasing p p
  | step {p r q : Word} : StepM p r → r.length ≤ p.length →
      ReachableNonincreasing r q → ReachableNonincreasing p q

/-- Each move is checked with the length of its own source as the cap. -/
theorem ReachableNonincreasing.of_transcript {p q : Word} (steps : List StepWitness)
    (h : steps.foldlM (fun v s => applyWitness v.length v s) p = some q) :
    ReachableNonincreasing p q := by
  induction steps generalizing p with
  | nil =>
    have hp : p = q := Option.some.inj h
    exact hp ▸ ReachableNonincreasing.refl p
  | cons s rest ih =>
    rw [List.foldlM_cons] at h
    cases hs : applyWitness p.length p s with
    | none => simp [hs] at h
    | some r =>
      obtain ⟨_, hle, hstep⟩ := applyWitness_sound hs
      exact .step hstep hle (ih (p := r) (by simpa [hs] using h))

theorem ReachableNonincreasing.bounded {p q : Word} {B : Nat}
    (h : ReachableNonincreasing p q) (hp : p.length ≤ B) : ReachableBounded B p q := by
  induction h with
  | refl => exact .refl _ hp
  | step hm hle _ ih => exact .step _ _ _ hp hm (ih (Nat.le_trans hle hp))

theorem StepM.increases_iff_tPlus {p q : Word} (h : StepM p q) :
    p.length < q.length ↔ TPlusStep p q := by
  constructor
  · intro hlt
    cases h with
    | cyclic hc => have := cyclicEq_length hc; omega
    | rot => simp at hlt
    | sym => simp at hlt
    | xMove hx => have := xMoveAtZero_length hx; omega
    | tMinus hd => have := tMinusAtHead_length hd; omega
    | tPlus ins => exact ins
  · rintro ⟨j, m, rev, hj, _, rfl⟩
    rw [tPlusAt_length _ _ _ _ hj]
    omega

/-- A path under cap B, split at its k insertions. The intervening segments can be empty. -/
inductive ReachableWithInsertions (B : Nat) : Nat → Word → Word → Prop
  | finish {p q} : p.length ≤ B → ReachableNonincreasing p q → ReachableWithInsertions B 0 p q
  | insert {p u v q k} : p.length ≤ B → ReachableNonincreasing p u → TPlusStep u v →
      ReachableWithInsertions B k v q → ReachableWithInsertions B (k + 1) p q

private theorem ReachableNonincreasing.length_le {p q : Word} (h : ReachableNonincreasing p q) :
    q.length ≤ p.length := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ hle _ ih => exact Nat.le_trans ih hle

theorem ReachableWithInsertions.bounded {B k : Nat} {p q : Word}
    (h : ReachableWithInsertions B k p q) : ReachableBounded B p q := by
  induction h with
  | finish hp seg => exact seg.bounded hp
  | insert hp seg ins _ ih =>
    exact (seg.bounded hp).trans (.step _ _ _ (Nat.le_trans seg.length_le hp) (.tPlus ins) ih)

/-- Even if the supplied cap is larger, k insertions can add at most 2k to the initial size. -/
theorem ReachableWithInsertions.bounded_by_count {B k : Nat} {p q : Word}
    (path : ReachableWithInsertions B k p q) : ReachableBounded (p.length + 2*k) p q := by
  induction path with
  | finish _ seg => exact seg.bounded (by omega)
  | @insert p u v q k _ seg ins _ ih =>
    have hu := seg.length_le
    have hv : v.length = u.length + 2 := by
      obtain ⟨j,m,rev,hj,_,rfl⟩ := ins
      exact tPlusAt_length _ _ _ _ hj
    exact (seg.bounded (by omega)).trans (.step _ _ _ (by omega) (.tPlus ins) (ih.mono (by omega)))

def HasMinInsertions (B : Nat) (p : Word) (goal : Word → Prop) (n : Nat) : Prop :=
  (∃ q, goal q ∧ ReachableWithInsertions B n p q) ∧
  ∀ {k q}, goal q → ReachableWithInsertions B k p q → n ≤ k

/-- Splitting an arbitrary bounded path at the insertions accounts for every move of StepM. -/
theorem ReachableBounded.exists_insertion_count {B : Nat} {p q : Word}
    (h : ReachableBounded B p q) : ∃ k, ReachableWithInsertions B k p q := by
  induction h with
  | refl p hp => exact ⟨0, .finish hp (.refl p)⟩
  | step p r q hp move _ ih =>
    obtain ⟨k, tail⟩ := ih
    by_cases hle : r.length ≤ p.length
    · refine ⟨k, ?_⟩
      cases tail with
      | finish _ seg => exact .finish hp (.step move hle seg)
      | insert _ seg ins rest => exact .insert hp (.step move hle seg) ins rest
    · exact ⟨k + 1, .insert hp (.refl p) (move.increases_iff_tPlus.mp (by omega)) tail⟩

end HardPetal
