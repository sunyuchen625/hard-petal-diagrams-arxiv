import CapPlate
import TrailConnection

namespace HardPetal.Petal.Fill
open AmbientTriangle Vertical Warp Set Board
noncomputable section
variable {n i j k : ℕ} {t r : ℝ} {y : Labels} {A B C : V} {F U D E : Set V}

open Space MedJM
variable {w p q : Word} {K T S : Set V}

/-- The drawing data contain neither a knot equivalence nor a path
in the petal calculus. -/
def Draws (w : Word) (K : Set V) :=
  IsPetalWord w ∧
    if w.length=1 then Loop K else Nonempty (Drawing (w.length/2) (heights w) K)

theorem model (g : IsPetalWord w) : Draws w (curve w) := by
  refine ⟨g,?_⟩
  rw [curve]
  split
  · exact square
  · rename_i k
    exact ⟨standard (size g k).1 _⟩

theorem Draws.poly (a : Draws w K) : Poly K := by
  obtain ⟨g,m⟩ := a
  split at m
  · exact m.poly
  exact m.some.poly

theorem Draws.to_model (a : Draws w K) : Iso K (curve w) := by
  obtain ⟨g,m⟩ := a
  unfold curve
  split
  · rename_i k
    rw [ite_eq_left k] at m
    exact m.reduce.trans square.reduce.symm
  rename_i k
  rw [ite_eq_right k] at m
  exact m.some.iso (size g k).1

theorem Draws.knot (a : Draws w K) : Knot K :=
  a.to_model.symm.knot (realization a.1).1

theorem Draws.spherical (a : Draws w K) : Spherical K (curve w) :=
  realized (compact_poly a.poly) a.to_model

theorem Draws.presented (a : Draws w K) : Presented K :=
  ⟨compact_poly a.poly,_,a.1,a.spherical⟩

/-- In particular, any two such drawings with the same word
are ambient isotopic with compact support. -/
theorem unique_knot (a : Draws w K) (b : Draws w T) : Iso K T ∧ Spherical K T := by
  have t := a.to_model.trans b.to_model.symm
  exact ⟨t,realized (compact_poly a.poly) t⟩

theorem invariant (a : Draws p K) (b : Draws q T) (t : Trail.Path p q) :
    Iso K T ∧ Spherical K T := by
  have u := a.to_model.trans ((Petal.path a.1 t.bounded).1.trans b.to_model.symm)
  exact ⟨u,realized (compact_poly a.poly) u⟩

theorem Draws.same (a : Draws p K) (b : Draws q T) :
    Spherical K T ↔ related p q := by
  have k := compact_poly a.poly
  have l := compact_poly b.poly
  exact ⟨fun t => (a.spherical.symm.trans t (compact _) k l).trans b.spherical (compact _) l
      (compact _),
    fun t => (a.spherical.trans t k (compact _) (compact _)).trans b.spherical.symm k (compact _) l⟩

def lengths (K : Set V) := {n : ℕ | ∃ w T, Draws w T ∧ Spherical K T ∧ w.length=n}

theorem length_set (a : IsCompact K) : lengths K=sizes K := by
  ext n
  constructor
  · rintro ⟨p,T,t,m,rfl⟩
    exact ⟨_,t.1,m.trans t.spherical a (compact_poly t.poly) (compact _),rfl⟩
  rintro ⟨p,t,m,rfl⟩
  exact ⟨_,_,model t,m,rfl⟩

theorem actual_minimum (k : Presented K) :
    IsLeast {n : ℕ | ∃ w T, Draws w T ∧ Spherical K T ∧ w.length=n}
      (petalNumber K k) := by
  change IsLeast (lengths K) _
  rw [length_set k.1]
  exact (Space.minimum k).1

theorem Draws.minimum (a : Draws p K) :
    Space.Least p ↔ ∀ q T, Draws q T → Spherical K T → p.length≤q.length := by
  constructor
  · exact fun m q _ b g => m.2 q b.1 ((a.same b).mp g)
  intro d
  exact ⟨a.1,fun q b g => d q _ (model b) ((a.same (model b)).mpr g)⟩

end
end HardPetal.Petal.Fill
