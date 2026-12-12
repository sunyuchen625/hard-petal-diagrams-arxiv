import HardPetal.Nonincreasing

namespace HardPetal

theorem ReachableNonincreasing.trans {p q r : Word} (first : ReachableNonincreasing p q)
    (tail : ReachableNonincreasing q r) : ReachableNonincreasing p r := by
  induction first with
  | refl => exact tail
  | step move le _ ih => exact .step move le (ih tail)

/-- Appending a nonincreasing segment preserves both the cap and the insertion count. -/
theorem ReachableWithInsertions.append_nonincreasing {B k : Nat} {p q r : Word}
    (first : ReachableWithInsertions B k p q) (tail : ReachableNonincreasing q r) :
    ReachableWithInsertions B k p r := by
  induction first with
  | finish hp seg => exact .finish hp (seg.trans tail)
  | insert hp seg ins _ ih => exact .insert hp seg ins (ih tail)

end HardPetal
