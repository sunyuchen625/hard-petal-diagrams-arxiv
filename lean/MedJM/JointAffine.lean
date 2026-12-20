import SphereAction

/-! Joint piecewise linearity in the original Euclidean coordinates.
A parameter is real time and real level. A spatial vector has one
padding coordinate and three position coordinates. The padding is
used for the square charts. Each rule is affine on finitely many
closed half-spaces, simultaneously in all six coordinates. -/
namespace HardPetal.Joint
open AmbientTriangle
noncomputable section

abbrev Scalar := ℝ → ℝ → W → ℝ
abbrev Vector := ℝ → ℝ → W → W
abbrev Region := ℝ → ℝ → W → Prop

inductive Aff : Scalar → Prop
  | t : Aff (fun t _ _ => t)
  | z : Aff (fun _ z _ => z)
  | form (a : LinearForm) : Aff (fun _ _ u => a.val u)
  | sum {f g} : Aff f → Aff g → Aff (fun t z u => f t z u + g t z u)
  | mul (a : ℝ) {f} : Aff f → Aff (fun t z u => a * f t z u)

theorem Aff.c (a : ℝ) : Aff (fun _ _ _ => a) := by
  simpa [LinearForm.val] using Aff.form ⟨a,0,0,0,0⟩

theorem Aff.x : Aff (fun _ _ u => u.2.1) := by
  simpa [LinearForm.val] using Aff.form ⟨0,0,1,0,0⟩

theorem Aff.y : Aff (fun _ _ u => u.2.2.1) := by
  simpa [LinearForm.val] using Aff.form ⟨0,0,0,1,0⟩

def Map (g : Vector) :=
  Aff (fun t z u => (g t z u).1) ∧ Aff (fun t z u => (g t z u).2.1) ∧
  Aff (fun t z u => (g t z u).2.2.1) ∧ Aff (fun t z u => (g t z u).2.2.2)

theorem identity : Map (fun _ _ u => u) := by
  exact ⟨by simpa [LinearForm.val] using Aff.form ⟨0,1,0,0,0⟩,Aff.x,Aff.y,
    by simpa [LinearForm.val] using Aff.form ⟨0,0,0,0,1⟩⟩

variable {f g : Vector} {a : Scalar}

theorem Map.pull (m : Map g) (b : Aff a) : Aff (fun t z u => a t z (g t z u)) := by
  induction b with
  | t => exact .t
  | z => exact .z
  | form x =>
    exact ((((Aff.c x.c).sum (.mul x.t m.1)).sum (.mul x.x m.2.1)).sum
      (.mul x.y m.2.2.1)).sum (.mul x.z m.2.2.2)
  | sum _ _ h k => exact h.sum k
  | mul a _ h => exact .mul a h

theorem Map.comp (m : Map f) (n : Map g) : Map (fun t z u => g t z (f t z u)) :=
  ⟨m.pull n.1,m.pull n.2.1,m.pull n.2.2.1,m.pull n.2.2.2⟩

inductive Cell : Region → Prop
  | all : Cell (fun _ _ _ => True)
  | half {a : Scalar} : Aff a → Cell (fun t z u => 0 ≤ a t z u)
  | inter {d e} : Cell d → Cell e → Cell (fun t z u => d t z u ∧ e t z u)

theorem Cell.pre {d : Region} (b : Cell d) (m : Map g) :
    Cell (fun t z u => d t z (g t z u)) := by
  induction b with
  | all => exact .all
  | half h => exact .half (m.pull h)
  | inter _ _ a b => exact .inter a b

theorem Cell.poly (l : List LinearForm) :
    Cell (fun _ _ u => ∀ a∈l, 0≤a.val u) := by
  induction l with
  | nil => simpa using Cell.all
  | cons a l ih =>
    simp only [List.forall_mem_cons]
    exact .inter (.half (.form a)) ih

end
end HardPetal.Joint
