import FrequencyPageA
import FrequencyPageB
import FrequencyPageC
import FrequencyPageD
import FrequencySmall
import FrequencyTotals

namespace PetalProbability.Frequency
open Finset Chance Dinner Events PetalumaBridge
open scoped Classical
noncomputable section
variable {m : ℕ}

open S4

/-- Supplement, exact counts for small words. The five entries in a row
are A, A ∩ B, R, D and C among the (N-1)! rooted cycles, N = 2m+5.
The four classes C, R ∖ C, D ∖ R and A ∖ D saturate the independent
inclusion-exclusion bound on A. No completeness of the search is assumed. -/
theorem s4 :
    Result 0 2 0 2 2 2 ∧
    Result 1 46 0 46 46 16 ∧
    Result 2 3106 576 2530 2710 964 ∧
    Result 3 315862 45232 270630 284336 89920 ∧
    Result 4 45132474 5748418 39384056 41876858 12942342 := by
  obtain ⟨a,b,c,d,e⟩ := caps
  exact ⟨totals (a:=2) (b:=0) (c:=0) (d:=0) a size5a
           (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _),
         totals (a:=16) (b:=30) (c:=0) (d:=0) b size7a size7b
           (Nat.zero_le _) (Nat.zero_le _),
         totals (a:=964) (b:=1566) (c:=180) (d:=396) c size9a size9b size9c size9d,
         totals (a:=89920) (b:=180710) (c:=13706) (d:=31526) d
           size11a size11b size11c size11d,
         totals (a:=12942342) (b:=26441714) (c:=2492802) (d:=3255616) e
           size13a size13b size13c size13d⟩

end
end PetalProbability.Frequency
