import FrequencyData
import FrequencyAccounts

namespace PetalProbability.Frequency
open HardPetal Chords Block Omega Lanes FigureEight
variable {m u i j k a b d r : ℕ} {p q w v : Word} {t : Table}

namespace S4
open Events
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem ord13b : t13b.check=true := by decide +kernel

end S4
end PetalProbability.Frequency
