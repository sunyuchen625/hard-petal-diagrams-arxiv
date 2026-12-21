import FrequencyData
import FrequencyAccounts

namespace PetalProbability.Frequency
open HardPetal Chords Block Omega Lanes FigureEight
variable {m u i j k a b d r : ℕ} {p q w v : Word} {t : Table}

namespace S4
open Events
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def firstLink (l : List Hint) := l.headD ⟨0,[],[],[],[]⟩

/-- Deliberately damaged input. Each conjunct must be rejected by the
same tests used for the table. Included in the independent replay. -/
theorem rejects :
    let c := firstLink h9c
    let d := firstLink h11d
    let T := t11d.data
    routes t9c.data [] = false ∧
    link t9c.data {c with tr := []} = false ∧
    routes t9c.data [{c with use := 0}] = false ∧
    request T {d with a := d.b} = false ∧
    shorten {T with rank := []} d = false ∧
    shorten T {d with use := 0} = false ∧
    ({t11a with skip := []} : Batch 3).check = false ∧
    ({t7a with width := 1} : Batch 1).check = false ∧
    basic {t7b.data with data := List.replicate 7 []} 7 = false ∧
    noGap ⟨1,[[],[1],[0,1],[1,1],[0,0,1]],[]⟩ = false ∧
    apart t9b.data = false ∧
    canMove t9a.data = false := by
  dsimp only
  repeat' first | apply And.intro | decide +kernel

end S4
end PetalProbability.Frequency
