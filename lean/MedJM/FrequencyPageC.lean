import FrequencyData
import FrequencyAccounts

namespace PetalProbability.Frequency
open HardPetal Chords Block Omega Lanes FigureEight
variable {m u i j k a b d r : ℕ} {p q w v : Word} {t : Table}

namespace S4
open Events
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem size13c : 2492802≤count (m:=4) (fun p => D p ∧ ¬R p) := by
  change t13c.amount≤_
  refine countedC t13c h13c ?_ ?_ ?_ ?_ ?_ <;>
    decide +kernel

end S4
end PetalProbability.Frequency
