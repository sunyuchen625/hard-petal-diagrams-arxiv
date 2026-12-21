import AffineReject

namespace HardPetal.AffineTest
open Angular Flat Zone
noncomputable section
variable {n i j k b d e p : ℕ} {w : Word} {G H : Type} [Group G] [CommGroup H] {a : ℕ → G}

open PetalSmall
def deny (p : ℕ) [Fact (Nat.Prime p)] (d e n : ℕ) :=
  ((((List.range (2*n)).map (·+1)).permutations'.map (0::·)).filter gapFree).all
    (reject p d e n)

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

def base (p : ℕ) [Fact (Nat.Prime p)] (d e : ℕ) := reject p d e 1 [0,1,2]

theorem simple : base 3 2 1 && base 5 2 1 && base 7 2 1 && base 29 14 7 := by
  decide +kernel

theorem short : deny 5 2 1 2 && deny 29 14 7 2 := by decide +kernel

theorem middle : deny 29 14 7 3=true := by decide +kernel

end
end HardPetal.AffineTest
