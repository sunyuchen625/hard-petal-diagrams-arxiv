import LiftPairs

namespace HardPetal.Vertical
noncomputable section

def axis (i : Fin 5) : Weights := fun j => if i=j then 1 else 0
def basis : List Weights := [axis 0,axis 1,axis 2,axis 3,axis 4]

theorem basis_pos : ∀ w∈basis, Positive w := by
  have p (i : Fin 5) : Positive (axis i) := by
    intro j; unfold axis; split <;> simp
  simp only [basis,List.forall_mem_cons,List.not_mem_nil]
  simp [p]

structure Plane where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  steep : 0<c

def Plane.val (u : Plane) (p : Mark) := u.a*p.x+u.b*p.y+u.c*p.z+u.d
def Plane.gap (u : Plane) (p : Mark) := u.val p-p.h

theorem gap_blend (u : Plane) (e : Strip) (r : ℝ) :
    u.gap (atPos e r) = blend r (u.gap e.a) (u.gap e.b) := by
  unfold Plane.gap Plane.val atPos blend
  dsimp only
  ring

theorem separates {e f : Strip} (h : Compatible e f) :
    ∃ u : Plane, (∀ p, On e p → p.h≤u.val p) ∧ (∀ q, On f q → u.val q≤q.h) := by
  obtain ⟨a,b,c,d,k⟩ := four (X e f) (Y e f) (Z e f) D (B e f) basis basis_pos (no_conflict h)
  have s := (k (axis 4) (by simp [basis])).2
  have u := (k (axis 0) (by simp [basis])).1
  have v := (k (axis 1) (by simp [basis])).1
  have w := (k (axis 2) (by simp [basis])).1
  have r := (k (axis 3) (by simp [basis])).1
  simp [X,Y,Z,D,B,col_eval,axis] at s u v w r
  let t : Plane := ⟨a,b,c,d,s⟩
  refine ⟨t,?_,?_⟩
  · rintro _ ⟨j,hj,lj,rfl⟩
    have hu : 0≤t.gap e.a := by unfold Plane.gap Plane.val; dsimp [t]; linarith
    have hv : 0≤t.gap e.b := by unfold Plane.gap Plane.val; dsimp [t]; linarith
    apply sub_nonneg.mp
    change 0≤t.gap _
    rw [gap_blend]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr lj) hu) (mul_nonneg hj hv)
  · rintro _ ⟨j,hj,lj,rfl⟩
    have hw : t.gap f.a≤0 := by unfold Plane.gap Plane.val; dsimp [t]; linarith
    have hr : t.gap f.b≤0 := by unfold Plane.gap Plane.val; dsimp [t]; linarith
    apply sub_nonpos.mp
    change t.gap _≤0
    rw [gap_blend]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr lj) hw)
      (mul_nonpos_of_nonneg_of_nonpos hj hr)

end
end HardPetal.Vertical
