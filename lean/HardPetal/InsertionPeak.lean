import HardPetal.Obstruction

namespace HardPetal

/-- Exactly r insertions on cyclic words. Changing the starting strand costs no insertion. -/
inductive Insertions (x : Word) : Nat → Word → Prop
  | refl : Insertions x 0 x
  | snoc {r y z} : Insertions x r y → TPlusStep y z → Insertions x (r + 1) z
  | cyclic {r y z} : Insertions x r y → CyclicEq y z → Insertions x r z

private theorem TPlusStep.length_eq {p q : Word} (h : TPlusStep p q) : q.length = p.length + 2 := by
  obtain ⟨j, m, rev, hj, _, rfl⟩ := h
  exact tPlusAt_length p j m rev hj

theorem Insertions.length_eq {x y : Word} {r : Nat} (h : Insertions x r y) :
    y.length = x.length + 2 * r := by
  induction h with
  | refl => simp
  | snoc _ step ih =>
    rw [step.length_eq, ih]
    omega
  | cyclic _ hc ih => exact (cyclicEq_length hc).symm.trans ih

private theorem delete_inserted_pair (p : Word) (m : Nat) (rev : Bool) :
    TMinusAtHead (tPlusAt p 0 m rev) p := by
  have cancel : (fun x => if x < m then x else x - 2) ∘ gShift m = id := by
    funext x
    by_cases hx : x < m
    · simp [Function.comp, gShift, hx]
    · simp [Function.comp, gShift, hx, show ¬ (x + 2 < m) by omega]
  cases rev
  · refine ⟨m, m + 1, p.map (gShift m), by simp [tPlusAt], Or.inl rfl, ?_⟩
    simp [List.map_map, Nat.min_eq_left (Nat.le_succ m), cancel]
  · refine ⟨m + 1, m, p.map (gShift m), by simp [tPlusAt], Or.inr rfl, ?_⟩
    simp [List.map_map, Nat.min_eq_right (Nat.le_succ m), cancel]

/-- Rebase at the inserted pair, delete it and restore the original basepoint. -/
private theorem TPlusStep.undo {p q : Word} {B : Nat} (h : TPlusStep p q) (hq : q.length ≤ B) :
    ReachableBounded B q p := by
  have hp : p.length ≤ B := by have := h.length_eq; omega
  obtain ⟨j, m, rev, hj, _, rfl⟩ := h
  have hc := tPlusAt_cyclicEq_zero p j m hj rev
  have hrot : CyclicEq p (rotPos j p) := ⟨j, rfl⟩
  exact .step _ _ _ hq (.cyclic hc)
    (.step _ _ _ ((cyclicEq_length hc) ▸ hq) (.tMinus (delete_inserted_pair _ m rev))
      (.step _ _ _ ((cyclicEq_length hrot) ▸ hp) (.cyclic (cyclicEq_symm hrot)) (.refl p hp)))

theorem Insertions.paths {x y : Word} {r B : Nat} (h : Insertions x r y) (hy : y.length ≤ B) :
    ReachableBounded B x y ∧ ReachableBounded B y x := by
  induction h with
  | refl => exact ⟨.refl _ hy, .refl _ hy⟩
  | @snoc _ p q _ step ih =>
    have hle : p.length ≤ B := by have := step.length_eq; omega
    obtain ⟨forward, back⟩ := ih hle
    exact ⟨forward.trans (.step _ _ _ hle (.tPlus step) (.refl _ hy)), (step.undo hy).trans back⟩
  | cyclic _ hc ih =>
    have hle := (cyclicEq_length hc).symm ▸ hy
    obtain ⟨forward, back⟩ := ih hle
    exact ⟨forward.trans (.step _ _ _ hle (.cyclic hc) (.refl _ hy)),
      .step _ _ _ hy (.cyclic (cyclicEq_symm hc)) back⟩

/-- H is the least cap for reaching a word of the fixed target size n. -/
def HasLeastPeak (n : Nat) (x : Word) (H : Nat) : Prop :=
  ∀ B, (∃ q : Word, q.length = n ∧ ReachableBounded B x q) ↔ H ≤ B

def HasExcess (n : Nat) (x : Word) (e : Nat) : Prop := HasLeastPeak n x (x.length + e)

/-- A path of petal words under an even cap already fits under the preceding odd cap. -/
private theorem drop_even_cap {B : Nat} {p q : Word} (hodd : B % 2 = 1) (hp : IsPetalWord p)
    (h : ReachableBounded (B + 1) p q) : ReachableBounded B p q := by
  induction h with
  | refl p hle => exact .refl p (by have := hp.1; omega)
  | step p r q hle hm _ ih =>
    exact .step p r q (by have := hp.1; omega) hm (ih (hm.preserves_isPetalWord hp))

theorem HasLeastPeak.of_odd_cap {B n : Nat} {p q : Word} (hodd : B % 2 = 1)
    (hp : IsPetalWord p) (hq : q.length = n) (upper : ReachableBounded (B + 2) p q)
    (lower : ∀ v : Word, v.length = n → ¬ ReachableBounded B p v) :
    HasLeastPeak n p (B + 2) := by
  intro cap
  constructor
  · rintro ⟨v, hv, path⟩
    apply Nat.le_of_not_gt
    intro hsmall
    have h : ReachableBounded (B + 1) p v := path.mono (by omega)
    exact lower v hv (drop_even_cap hodd hp h)
  · exact fun h => ⟨q, hq, upper.mono h⟩

theorem Insertions.leastPeak {x y : Word} {r n H : Nat} (h : Insertions x r y)
    (hx : HasLeastPeak n x H) : HasLeastPeak n y (max y.length H) := by
  intro B
  constructor
  · rintro ⟨q, hq, path⟩
    have hy := path.head_le
    exact Nat.max_le.mpr ⟨hy, (hx B).mp ⟨q, hq, (h.paths hy).1.trans path⟩⟩
  · intro hB
    obtain ⟨hy, hH⟩ := Nat.max_le.mp hB
    obtain ⟨q, hq, path⟩ := (hx B).mpr hH
    exact ⟨q, hq, (h.paths hy).2.trans path⟩

/-- Natural subtraction expresses max(0, e - 2r), including saturation at zero. -/
theorem Insertions.excess {x y : Word} {r n e : Nat} (h : Insertions x r y)
    (hx : HasExcess n x e) : HasExcess n y (e - 2 * r) := by
  have hlen := h.length_eq
  have peak := h.leastPeak hx
  change HasLeastPeak n y (y.length + (e - 2 * r))
  rwa [show max y.length (x.length + e) = y.length + (e - 2 * r) by omega] at peak

end HardPetal
