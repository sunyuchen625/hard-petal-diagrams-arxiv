import WarpLattice

namespace HardPetal.Warp
open AmbientTriangle Vertical Set
noncomputable section

namespace Cutoff

def Cut (f g : Scalar) (M R : ℝ) :=
  PL g ∧ ∀ t : ℝ, ∀ w : W,
  (M*t ≤ M+R+f (t,w.2) ↔ t≤g w) ∧ (M+R+f (t,w.2) ≤ M*t ↔ g w≤t)

def flat : W → W := fun x => (0,x.2)
theorem flat_pl : PLMap flat := ⟨PL.c _,PL.x,PL.y,PL.z⟩

theorem solve {f : Scalar} (p : Tree f) :
    ∃ L : ℝ, ∀ M : ℝ, L<M → ∀ R, ∃ g, Cut f g M R := by
  induction p with
  | @leaf a h pl =>
    refine ⟨a,fun M k R => ⟨fun x => (M-a)⁻¹*(M+R+h (0,x.2)),
      ((PL.c _).add (pl.pre flat_pl)).scale _,?_⟩⟩
    intro t w
    have m := sub_pos.mpr k
    simp only [←scale_le m,←le_scale m]
    constructor <;> constructor <;> intro <;> linarith
  | @lo x y _ _ l r =>
    obtain ⟨a,u⟩ := l
    obtain ⟨b,v⟩ := r
    refine ⟨max a b,fun M h R => ?_⟩
    obtain ⟨f,p,s⟩ := u M ((le_max_left ..).trans_lt h) R
    obtain ⟨g,q,t⟩ := v M ((le_max_right ..).trans_lt h) R
    refine ⟨_,p.lo q,?_⟩
    intro z w
    simp only [←min_add_add_left,le_min_iff,min_le_iff,(s z w).1,(s z w).2,(t z w).1,(t z w).2]
    trivial
  | @hi x y _ _ l r =>
    obtain ⟨a,u⟩ := l
    obtain ⟨b,v⟩ := r
    refine ⟨max a b,fun M h R => ?_⟩
    obtain ⟨f,p,s⟩ := u M ((le_max_left ..).trans_lt h) R
    obtain ⟨g,q,t⟩ := v M ((le_max_right ..).trans_lt h) R
    refine ⟨_,p.hi q,?_⟩
    intro z w
    simp only [←max_add_add_left,max_le_iff,le_max_iff,(s z w).1,(s z w).2,(t z w).1,(t z w).2]
    trivial

def size (p : V) := max |p.1| (max |p.2.1| |p.2.2|)
def localTime (M R t : ℝ) (p : V) := max 0 (min t (M⁻¹*(M+R + -size p)))
def whenAt (u : Scalar) (w : W) := max 0 (min w.1 (u w))

theorem late {M R : ℝ} (h : 0<M) (p : V) (u : size p≤R) : localTime M R 1 p=1 := by
  rw [localTime,min_eq_left ((scale_le h).mp (by linarith)),max_eq_right zero_le_one]

theorem home {M R : ℝ} (h : 0<M) (t : ℝ) (p : V) (u : p∈far (M+R)) :
    localTime M R t p=0 := by
  have e : M+R≤size p := by
    simp only [size,le_max_iff]
    exact u
  exact max_eq_left ((min_le_right _ _).trans ((le_scale h).mp (by linarith)))

theorem begin_time (M R : ℝ) (p : V) : localTime M R 0 p=0 :=
  max_eq_left (min_le_left ..)

end Cutoff

end
end HardPetal.Warp
