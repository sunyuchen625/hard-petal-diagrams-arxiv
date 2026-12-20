import LiftAmbient
import ManuscriptRows

/-! Compactly supported polygonal moves in the three coordinate
directions. Every change is made by an ambient space-time map. -/
namespace HardPetal.Warp
open AmbientTriangle Vertical Set
noncomputable section

def far (r : ℝ) : Set V := {p | r≤|p.1| ∨ r≤|p.2.1| ∨ r≤|p.2.2|}

def Iso (A B : Set V) := ∃ r : ℝ, 0<r ∧ Nonempty (RelMove (far r) A B)

variable {A B C U U' : Set V}

def narrow (h : RelMove U A B) (e : U' ⊆ U) : RelMove U' A B :=
  ⟨h.H,h.level,h.forward,h.backward,h.start,fun t p v => h.fixed t p (e v),h.finish⟩

theorem far_mono {r s : ℝ} (h : r≤s) : far s ⊆ far r := by
  rintro _ (t|t|t)
  · exact .inl (h.trans t)
  · exact .inr (.inl (h.trans t))
  · exact .inr (.inr (h.trans t))

theorem Iso.trans (u : Iso A B) (v : Iso B C) : Iso A C := by
  obtain ⟨r,p,⟨h⟩⟩ := u
  obtain ⟨s,_,⟨g⟩⟩ := v
  exact ⟨max r s,p.trans_le (le_max_left ..),
    ⟨(narrow h (far_mono (le_max_left ..))).comp (narrow g (far_mono (le_max_right ..)))⟩⟩

theorem Iso.symm (u : Iso A B) : Iso B A := by
  obtain ⟨r,p,⟨h⟩⟩ := u
  exact ⟨r,p,⟨h.flip⟩⟩

inductive Axis | X | Y | Z

def Axis.turn : Axis → Chart
  | .X => ⟨⟨⟨fun p => (p.2.2,p.1,p.2.1),fun p => (p.2.1,p.2.2,p.1),
        fun _ => rfl,fun _ => rfl⟩,by fun_prop,by fun_prop⟩,
      ⟨PL.time,PL.z,PL.x,PL.y⟩,⟨PL.time,PL.y,PL.z,PL.x⟩⟩
  | .Y => ⟨⟨⟨fun p => (p.1,p.2.2,p.2.1),fun p => (p.1,p.2.2,p.2.1),
        fun _ => rfl,fun _ => rfl⟩,by fun_prop,by fun_prop⟩,
      ⟨PL.time,PL.x,PL.z,PL.y⟩,⟨PL.time,PL.x,PL.z,PL.y⟩⟩
  | .Z => ⟨Homeomorph.refl _,⟨PL.time,PL.x,PL.y,PL.z⟩,⟨PL.time,PL.x,PL.y,PL.z⟩⟩

theorem Axis.support (d : Axis) {r : ℝ} (p : 0<r) :
    far (5*r) ⊆ d.turn.map '' exterior r := by
  intro x a
  refine ⟨_,?_,d.turn.map.apply_symm_apply x⟩
  have h : 3*r ≤ 5*r := by linarith
  cases d <;> rcases a with t|t|t <;>
    first | exact Or.inl (h.trans t) | exact Or.inr (.inl (h.trans t)) |
      exact Or.inr (.inr t)

def draw (d : Axis) (b : Bool) (l : List Strip) :=
  d.turn.map '' carriers (edges b l)

abbrev Rule := ℝ → ℝ → ℝ → ℝ → Prop

def Wires (d : Axis) (P : Rule) (A B : Set V) := ∃ l : List Strip,
  draw d false l=A ∧ draw d true l=B ∧ ∀ p, Trace l p → P p.x p.y p.z p.h

def Safe (P : Rule) := ∀ x y u v w z, P x y u v → P x y w z →
  (u≤w → v≤z) ∧ (u<w → v<z)

theorem Wires.iso {d : Axis} {P : Rule} (w : Wires d P A B) (s : Safe P) :
    Iso A B := by
  obtain ⟨l,rfl,rfl,t⟩ := w
  have valid : Ordered l := by
    rintro ⟨x,y,u,v⟩ ⟨a,b,f,g⟩ h k rfl rfl
    exact s _ _ _ _ _ _ (t _ h) (t _ k)
  obtain ⟨r,p,h,_⟩ := matching_lifts valid
  exact ⟨5*r,by positivity,⟨narrow (h.transport d.turn) (d.support p)⟩⟩

end
end HardPetal.Warp
