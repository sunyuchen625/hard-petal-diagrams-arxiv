import OrbitDouble

namespace PetalProbability.Orbit
open Finset Chance Local Marks Series Lengths Flow HardPetal PetalumaBridge
open scoped Classical
noncomputable section
variable {m : ℕ} {S T D : Finset (H m)} {s : Panel m} {p q : P m}
variable {x y z i j a b u v : H m}
variable {o : Order m} {k t : ℕ}

open Asymptotics Filter

theorem recut_stable {p q : Word} (t : CyclicEq p q) (h : Block.Safe p) : Block.Safe q :=
  h.step (Block.reach_recut (.cut (.refl p) t) le_rfl) (cyclicEq_length t).symm

theorem exits (m : ℕ) : Events.exits m=Pr (m:=m) Flow.exit := by
  have k := cyclic (m:=m) (fun p => gapFree p ∧ ¬Block.Safe (toWord p)) fun p z =>
    and_congr (PetalProbability.Match.shift_A p z)
      (not_congr ⟨recut_stable (cyclicEq_symm (Chance.cut p z)),recut_stable (Chance.cut p z)⟩)
  simp only [avoid_iff] at k
  exact k

def error := overhead+1135120
theorem exit_expansion (h : 20≤m) :
    |Events.exits m-6*Local.c/(N m)^2|≤error/(N m)^3 := by
  rw [exits,error,add_div]
  exact tri (difference h) (direct h)

def stableTerm (m : ℕ) := Local.c*(1-4/N m-6/(N m)^2)
theorem result (h : 20≤m) :
    |Events.stable m-stableTerm m|≤(Dinner.errorConstant+error)/(N m)^3 := by
  have z := abs_sub (Events.avoid m-Local.c*(1-4/N m)) (Events.exits m-6*Local.c/(N m)^2)
  rw [show Events.avoid m-Local.c*(1-4/N m)-(Events.exits m-6*Local.c/(N m)^2)=
      Events.stable m-stableTerm m by rw [Events.exits_eq,stableTerm];ring] at z
  rw [add_div]
  exact z.trans (add_le_add (Dinner.avoid_error (by omega)) (exit_expansion h))

/-- No decrease under the original cap, quantifying over all finite paths
of the manuscript's six moves, on the original cyclic probability space. -/
theorem theorem51_D :
    (fun m => Events.stable m-Real.exp (-2)*(1-4/N m-6/(N m)^2))
      =O[atTop] (fun m => (N m)⁻¹^3) :=
  third_order (f:=Events.stable) (g:=stableTerm) result

end
end PetalProbability.Orbit
