import FrequencyData
import FrequencyAccounts

namespace PetalProbability.Frequency
open HardPetal Chords Block Omega Lanes FigureEight
variable {m u i j k a b d r : ℕ} {p q w v : Word} {t : Table}

namespace S4
open Events
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem size5a : 2≤count (m:=0) C := by
  change t5a.amount≤_
  refine countedA t5a ?_ ?_ <;>
    decide +kernel

theorem size7a : 16≤count (m:=1) C := by
  change t7a.amount≤_
  refine countedA t7a ?_ ?_ <;>
    decide +kernel

theorem size7b : 30≤count (m:=1) (fun p => R p ∧ ¬C p) := by
  change t7b.amount≤_
  refine countedB t7b ?_ ?_ ?_ ?_ <;>
    decide +kernel

theorem size9a : 964≤count (m:=2) C := by
  change t9a.amount≤_
  refine countedA t9a ?_ ?_ <;>
    decide +kernel

theorem size9b : 1566≤count (m:=2) (fun p => R p ∧ ¬C p) := by
  change t9b.amount≤_
  refine countedB t9b ?_ ?_ ?_ ?_ <;>
    decide +kernel

theorem size9c : 180≤count (m:=2) (fun p => D p ∧ ¬R p) := by
  change t9c.amount≤_
  refine countedC t9c h9c ?_ ?_ ?_ ?_ ?_ <;>
    decide +kernel

theorem size9d : 396≤count (m:=2) (fun p => A p ∧ ¬D p) := by
  change t9d.amount≤_
  refine countedD t9d (h9d.headD ⟨0,[],[],[],[]⟩) ?_ ?_ ?_ ?_ ?_ <;>
    decide +kernel

theorem size11a : 89920≤count (m:=3) C := by
  change t11a.amount≤_
  refine countedA t11a ?_ ?_ <;>
    decide +kernel

theorem size11b : 180710≤count (m:=3) (fun p => R p ∧ ¬C p) := by
  change t11b.amount≤_
  refine countedB t11b ?_ ?_ ?_ ?_ <;>
    decide +kernel

theorem size11c : 13706≤count (m:=3) (fun p => D p ∧ ¬R p) := by
  change t11c.amount≤_
  refine countedC t11c h11c ?_ ?_ ?_ ?_ ?_ <;>
    decide +kernel

theorem size11d : 31526≤count (m:=3) (fun p => A p ∧ ¬D p) := by
  change t11d.amount≤_
  refine countedD t11d (h11d.headD ⟨0,[],[],[],[]⟩) ?_ ?_ ?_ ?_ ?_ <;>
    decide +kernel

end S4
end PetalProbability.Frequency
