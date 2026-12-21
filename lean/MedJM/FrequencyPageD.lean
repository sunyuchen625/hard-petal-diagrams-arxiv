import FrequencyData
import FrequencyAccounts

namespace PetalProbability.Frequency
open HardPetal Chords Block Omega Lanes FigureEight
variable {m u i j k a b d r : ℕ} {p q w v : Word} {t : Table}

namespace S4
open Events
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem size13d : 3255616≤count (m:=4) (fun p => A p ∧ ¬D p) := by
  change t13d.amount≤_
  refine countedD t13d (h13d.headD ⟨0,[],[],[],[]⟩) ?_ ?_ ?_ ?_ ?_ <;>
    decide +kernel

end S4
end PetalProbability.Frequency
