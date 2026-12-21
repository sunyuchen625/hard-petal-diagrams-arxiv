import DrawingMotion

namespace HardPetal.Drawing
open AmbientTriangle Vertical Warp Set

namespace Controls

private def sample (a b : ℤ) : Lines :=
  [((0,0,a),(2,2,a)), ((2,0,b),(0,2,b))]

/-- A positive control and four ways to corrupt it. Swapping depths
or collapsing them loses strict order at the *interior* crossing.
The other checks detect a changed base projection and truncation. -/
theorem checks :
    check .Z (sample 0 2) (sample 3 4)=true ∧
    check .Z (sample 0 2) (sample 4 3)=false ∧
    check .Z (sample 0 2) (sample 3 3)=false ∧
    check .Y (sample 0 2) (sample 3 4)=false ∧
    check .Z (sample 0 2) ((sample 3 4).take 1)=false := by decide +kernel

end Controls
end HardPetal.Drawing
