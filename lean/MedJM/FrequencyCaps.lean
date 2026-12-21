import FrequencyUpper

namespace PetalProbability.Frequency
open Finset Chance Dinner Events PetalumaBridge
open scoped Classical
noncomputable section
variable {m : ℕ}

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem caps :
    bound 0=2 ∧ bound 1=46 ∧ bound 2=3106 ∧
    bound 3=315862 ∧ bound 4=45132474 := by decide +kernel

end
end PetalProbability.Frequency
