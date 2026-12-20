import WarpSphere

namespace HardPetal.Warp
open AmbientTriangle Vertical Set
noncomputable section

namespace CompactSphere
open Cutoff

variable {R : ℝ} {A B : Set V} {F : W ≃ₜ W}

/-- On each of the two closed half-spaces the time and fourth
coordinate are unchanged. All other coordinates are given by
finite affine pieces in time and the three spatial coordinates.
The descriptions agree on the common closed face. -/
def Facets (e : Track R → Track R) := ∃ G : W → W, PolyhedralMap G ∧
  ∀ t : ℝ, ∀ x : S3 R, (e (t,x)).1=t ∧ (e (t,x)).2.val.1=x.val.1 ∧
    (0≤x.val.1 → (e (t,x)).2.val.2=(G (t,x.val.2)).2) ∧
    (x.val.1≤0 → e (t,x)=(t,x))

theorem facets (h : anchor R F) (p : PLMap F) : Facets (run h) := by
  refine ⟨F,p.polyhedral,?_⟩
  intro t x
  rcases lt_trichotomy x.val.1 0 with k|k|k
  · simp [run,k.not_ge]
  · have z : top h (t,x)=x := seam _ _ k.symm
    have eq : run h (t,x)=(t,top h (t,x)) := by rw [run];simp [k.ge]
    rw [eq]
    exact ⟨rfl,rfl,fun _ => rfl,fun _ => congrArg (Prod.mk t) z⟩
  · simp [run,k.le,k.not_ge,top]

def cap (R : ℝ) (A : Set V) := {x : S3 R | x.val.1=R ∧ x.val.2∈A}

def Within (R : ℝ) (A : Set V) := ∀ x∈A, size x<R

theorem cap_mem (q : 0<R) (m : Within R A) (x : V) (p : x∈A) :
    (R,x)∈Metric.sphere (0:W) R :=
  sphere_iff.mpr (by rw [abs_of_pos q,max_eq_left (m x p).le])

theorem cap_shape (q : 0<R) (a : Within R A) : Nonempty (↥A ≃ₜ ↥(cap R A)) := by
  let f : ↥A → ↥(cap R A) :=
    fun x => ⟨⟨(R,x.val),cap_mem q a _ x.property⟩,rfl,x.property⟩
  let g : ↥(cap R A) → ↥A := fun y => ⟨y.val.val.2,y.property.2⟩
  refine ⟨⟨⟨f,g,fun _ => rfl,?_⟩,?_,?_⟩⟩
  · intro y
    exact Subtype.ext (Subtype.ext (Prod.ext y.property.1.symm rfl))
  · unfold f;fun_prop
  · unfold g;fun_prop

def SphereIso (R : ℝ) (A B : Set V) :=
  Within R A ∧ Within R B ∧
  ∃ H : Track R ≃ₜ Track R, Facets H ∧ Facets H.symm ∧
    (∀ w, (H w).1=w.1) ∧ (∀ x, H (0,x)=(0,x)) ∧
    (∀ t (x : S3 R), x.val.1≠R → H (t,x)=(t,x)) ∧
    (fun x => (H (1,x)).2) '' cap R A=cap R B

theorem acts (h : anchor R F) (e : ∀ w, (F w).1=w.1) (_p : 0<R)
    (x : S3 R) (t : ℝ) (q : x.val.1≠R) : act h e (t,x)=(t,x) := by
  by_cases k : 0≤x.val.1
  · have m : max |x.val.1| (size x.val.2)=R := sphere_iff.mp x.property
    rw [abs_of_nonneg k] at m
    have u : R≤size x.val.2 := by grind
    change run h (t,x)=_
    simp only [run,ite_eq_left k,top,h _ _ u]
  · change run h (t,x)=_
    simp [run,k]

end CompactSphere

end
end HardPetal.Warp
