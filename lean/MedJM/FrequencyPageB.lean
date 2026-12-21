import FrequencyData
import FrequencyAccounts
import FrequencyOrder

namespace PetalProbability.Frequency
open HardPetal Chords Block Omega Lanes FigureEight
variable {m u i j k a b d r : ℕ} {p q w v : Word} {t : Table}

namespace S4
open Events
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem size13b : 26441714≤count (m:=4) (fun p => R p ∧ ¬C p) := by
  change t13b.amount≤_
  refine countedB t13b ord13b ?_ ?_ ?_ <;>
    decide +kernel

end S4
end PetalProbability.Frequency
