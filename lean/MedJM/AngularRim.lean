import AngularCover

namespace HardPetal.Angular
open AmbientTriangle Set Filter Topology Petal Flat Zone
noncomputable section

variable {G : Type} [Group G] {n i j k : ℕ} {x y z : Plane} {K : Set V} {u v : V → G}

def slot (n k : ℕ) := (2*k)%(N n)
def size (n k : ℕ) : ℝ := if k<n then n-(k:ℝ) else if k=n then 1/2 else (k:ℝ)-n

theorem inside (n k : ℕ) : slot n k<N n :=
  Nat.mod_lt _ (by unfold N;omega)

theorem slots (l : i<N n) : ∃ k<N n, slot n k=i := by
  unfold slot N at *
  by_cases a : i%2=0
  · refine ⟨i/2,by omega,?_⟩
    rw [Nat.mod_eq_of_lt (by omega)];omega
  refine ⟨n+1+i/2,by omega,?_⟩
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  omega

theorem large (n k : ℕ) : 1/2 ≤ size n k := by
  unfold size
  split_ifs with e f
  · have g : (k:ℝ)+1≤n := by exact_mod_cast e
    linarith
  · exact le_rfl
  have g : (n:ℝ)+1≤k := by exact_mod_cast (show n+1≤k by omega)
  linarith

theorem rim (l : k<N n) :
    tip n (slot n k) 0=size n k • dir n (2*k) ∧
    tip n (slot n k) 1=size n k • dir n (2*k+1) := by
  unfold slot size dir N at *
  rcases lt_trichotomy k n with m|rfl|m
  · rw [Nat.mod_eq_of_lt (by omega),ite_eq_left m,ite_eq_left (by omega),ite_eq_left (by omega)]
    simp [tip,(even_rim m _).1,(even_rim m _).2]
    constructor
    all_goals ring
  · rw [Nat.mod_eq_of_lt (by omega),ite_eq_right (by omega),ite_eq_left rfl,ite_eq_left (by omega),
      ite_eq_right (by omega)]
    simp [tip,center_z,Fan.outerX,(axis_top _).1,(axis_top _).2,Vertical.blend]
    constructor
    all_goals ring
  obtain ⟨b,rfl⟩ : ∃ b, k=n+1+b := ⟨k-(n+1),by omega⟩
  have e : b<n := by omega
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega),
    show 2*(n+1+b)-(2*n+1)=2*b+1 by omega,ite_eq_right (by omega),ite_eq_right (by omega),
    ite_eq_right (by omega),ite_eq_right (by omega)]
  simp [tip,(odd_rim e _).1,(odd_rim e _).2]
  constructor
  all_goals ring

theorem even (l : k<N n) : 2*k<L n := by unfold L N at *;omega
theorem odd (l : k<N n) : 2*k+1<L n := by unfold L N at *;omega
theorem to_odd (l : k<N n) : next n (2*k)=2*k+1 :=
  ite_eq_right (odd l).ne

end
end HardPetal.Angular
