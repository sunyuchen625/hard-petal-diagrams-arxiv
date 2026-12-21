import OrbitDecrease

namespace PetalProbability
open Asymptotics Filter Chance Events
noncomputable section

/-- Theorem 5.1. Here N m = 2m+5 enumerates odd lengths; Events.prob
counts one representative per cyclic word. No premise about knot type,
avoidance estimates, Poisson laws or enumeration is required. -/
theorem theorem51 :
    ((fun m => Events.loss m-Real.exp (-2)*(1/N m+3/(2*(N m)^2)))
      =O[atTop] (fun m => (N m)⁻¹^3)) ∧
    ((fun m => rigid m-Real.exp (-2)*(1-5/N m-3/(2*(N m)^2)))
      =O[atTop] (fun m => (N m)⁻¹^3)) ∧
    ((fun m => stable m-Real.exp (-2)*(1-4/N m-6/(N m)^2))
      =O[atTop] (fun m => (N m)⁻¹^3)) ∧
    ((fun m => locked m-Real.exp (-3))
      =O[atTop] (fun m => (N m)⁻¹)) ∧
    ∀ m, 2≤m →
      Events.loss m ≤ 3/8*(N m*(N m+2)/((N m-2)*(N m-4)*(N m-6))) ∧
      |avoid m - Real.exp (-2)|≤9/(4*N m) ∧ |rigid m - Real.exp (-2)|≤3/N m :=
  ⟨Lengths.theorem51_AB,Lengths.theorem51_R,Orbit.theorem51_D,theorem51_C,
    fun _ h => ⟨(finite h).1,(finite h).2.1,(finite h).2.2.1⟩⟩

end
end PetalProbability
#print axioms PetalProbability.theorem51
