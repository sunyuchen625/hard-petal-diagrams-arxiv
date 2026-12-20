import AtlasRecover

/-! Regularity follows from the formulas on a covering family.
The inverse certificates are retained even when different parameter
values on the cut give the same point. -/
namespace HardPetal.Atlas
open AmbientTriangle Fill
noncomputable section

variable {S I U V : Type*} [TopologicalSpace S]
variable {c : Placement S} {h : S ≃ₜ S}

def Local (c : Placement S) (h : S ≃ₜ S) (p : U → S) :=
  Bi (tag c ∘ p) (tag c ∘ h ∘ p)

theorem Local.finish {p : U → S} (a : Local c h p) (m : Function.Surjective p) :
    Regular c h := by
  have e (f g : S → W) (x y) : join (f ∘ p) (g ∘ p) x y ↔ join f g x y := by
    constructor
    · rintro ⟨u,rfl,rfl⟩
      exact ⟨p u,rfl,rfl⟩
    · rintro ⟨s,rfl,rfl⟩
      obtain ⟨u,rfl⟩ := m s
      exact ⟨u,rfl,rfl⟩
  exact ⟨a.fwd.change (e (tag c) (tag c ∘ h)),a.bwd.change (e (tag c ∘ h) (tag c))⟩

theorem Local.add {p : U → S} {q : V → S} (a : Local c h p) (b : Local c h q) :
    Local c h (Sum.elim p q) := by
  have e (f g : S → W) (x y) :
      join (f ∘ p) (g ∘ p) x y ∨ join (f ∘ q) (g ∘ q) x y ↔
      join (f ∘ Sum.elim p q) (g ∘ Sum.elim p q) x y := by
    constructor
    · rintro (⟨u,rfl,rfl⟩|⟨v,rfl,rfl⟩)
      · exact ⟨.inl u,rfl,rfl⟩
      · exact ⟨.inr v,rfl,rfl⟩
    · rintro ⟨u|v,rfl,rfl⟩
      · exact .inl ⟨u,rfl,rfl⟩
      · exact .inr ⟨v,rfl,rfl⟩
  exact ⟨(a.fwd.union b.fwd).change (e (tag c) (tag c ∘ h)),(a.bwd.union b.bwd).change (e (tag c ∘ h) (tag c))⟩

theorem Local.family [Finite I] {p : (Σ _ : I, U) → S}
    (a : ∀ i, Local c h (fun u => p ⟨i,u⟩)) : Local c h p := by
  have e (f g : S → W) (x y) :
      (∃ i, join (fun u => f (p ⟨i,u⟩)) (fun u => g (p ⟨i,u⟩)) x y) ↔
      join (f ∘ p) (g ∘ p) x y := by
    constructor
    · rintro ⟨i,u,rfl,rfl⟩
      exact ⟨⟨i,u⟩,rfl,rfl⟩
    · rintro ⟨⟨i,u⟩,rfl,rfl⟩
      exact ⟨i,u,rfl,rfl⟩
  exact ⟨(many (fun i => (a i).fwd)).change (e (tag c) (tag c ∘ h)),(many (fun i => (a i).bwd)).change (e (tag c ∘ h) (tag c))⟩

def Fits (c : Placement S) (u : U → W) (p : U → S) := Bi u (tag c ∘ p)

theorem direct {u : U → W} {p q : U → S} (i : Function.Injective u)
    (a : Fits c u p) (b : Fits c u q) (e : ∀ x, h (p x) = q x) :
    Local c h p := (a.flip.trans b i).eq (fun _ => rfl)
      (fun x => congrArg (tag c) (e x).symm)

theorem byFormula {p q : Q → S} {d : Q ≃ₜ Q}
    (a : Fits c sq p) (b : Fits c sq q) (m : Bi sq (sq ∘ d))
    (e : ∀ x, h (p x) = q (d x)) : Local c h p :=
  direct inj a (m.trans (b.reparam d.surjective) (inj.comp d.injective) :
    Fits c sq (q ∘ d)) e

end
end HardPetal.Atlas
