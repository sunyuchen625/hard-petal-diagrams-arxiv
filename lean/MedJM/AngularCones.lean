import AngularOrder

namespace HardPetal.Angular
open AmbientTriangle Set Filter Topology Petal Flat Zone
noncomputable section

variable {G : Type} [Group G] {n i j k : ℕ} {x y z : Plane} {K : Set V} {u v : V → G}

def wedge (n i : ℕ) := {z | 0≤det (dir n i) z ∧ 0≤det z (dir n (next n i))}
def gap (n i : ℕ) := turn (dir n i) (dir n (next n i))
def beam (n i : ℕ) := {z | ∃ t : ℝ, 0<t ∧ z=t • dir n i}

theorem closed (n i : ℕ) : IsClosed (wedge n i) :=
  (isClosed_le continuous_const (by unfold det;fun_prop : Continuous (det (dir n i)))).inter
    (isClosed_le continuous_const (by unfold det;fun_prop : Continuous fun z => det z (dir n (next n i))))

theorem inc : gap n i ⊆ wedge n i := fun _ e => ⟨e.1.le,e.2.le⟩

theorem sign (l : i<L n) (r : j<L n) :
    det (dir n i) (dir n j)≤0 ↔ ¬((i<j ∧ j< i+N n) ∨ j+N n< i) := by
  rw [←order l r,not_lt]

theorem wall (l : i<L n) (r : j<L n) (e : i≠j) :
    (det (dir n i) (dir n j)≤0 ∧ det (dir n i) (dir n (next n j))≤0) ∨
    (det (dir n j) (dir n (next n i))≤0 ∧ det (dir n (next n j)) (dir n (next n i))≤0) := by
  rw [sign l r,sign l (follows r),sign r (follows l),sign (follows r) (follows l)]
  unfold next N L at *
  split_ifs <;> omega

theorem away (h : 1≤n) (l : i<L n) (r : j<L n) (u : x∈gap n i) (v : x∈wedge n j) : i=j := by
  by_contra ne
  have w := direct h r
  have a := div_nonneg v.2 w.le
  have b := div_nonneg v.1 w.le
  rcases wall l r ne with ⟨e,f⟩|⟨e,f⟩
  · apply u.1.not_ge
    conv_lhs => rw [recover w x]
    rw [show ∀ d x y, det d (x+y) = det d x + det d y by intro d x y;simp [det];ring,
      det_right,det_right]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos a e) (mul_nonpos_of_nonneg_of_nonpos b f)
  apply u.2.not_ge
  conv_lhs => rw [recover w x]
  rw [show ∀ d x y, det (x+y) d=det x d+det y d by intro d x y;simp [det];ring,
    det_left,det_left]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos a e) (mul_nonpos_of_nonneg_of_nonpos b f)

theorem adjacent (_h : 1≤n) (l : i<L n) (r : j<L n) (u : x∈beam n i) (v : x∈wedge n j) :
    i=j ∨ i=next n j := by
  obtain ⟨t,b,rfl⟩ := u
  obtain ⟨p,q⟩ := v
  rw [det_right, mul_nonneg_iff_of_pos_left b,Zone.reverse, neg_nonneg,sign l r] at p
  rw [det_left, mul_nonneg_iff_of_pos_left b,Zone.reverse,neg_nonneg,sign (follows r) l] at q
  unfold next N L at *
  split_ifs at * <;> omega

end
end HardPetal.Angular
