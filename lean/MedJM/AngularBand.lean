import AngularTiny

namespace HardPetal.Angular
open AmbientTriangle Set Filter Topology Petal Flat Zone
noncomputable section

variable {G : Type} [Group G] {n i j k : ℕ} {x y z : Plane} {K : Set V} {u v : V → G} {a : ℕ → G}
variable {w : Word} {p q : V} {b : ℕ}

structure Legal (w : Word) (n : ℕ) : Prop where
  valid : IsPetalWord w
  depth : 1≤n
  width : w.length=N n

def level (w : Word) (i : ℕ) : ℕ := w[i%w.length]!
def band (n b : ℕ) : Set V :=
  {p | ‖proj n p‖<1/4 ∧ b-1<p.2.1 ∧ p.2.1<b}

theorem band_open (n b : ℕ) : IsOpen (band n b) :=
  (isOpen_lt (project n).norm (continuous_const (y:=(1:ℝ)/4))).inter
    ((isOpen_lt (continuous_const (y:=(b:ℝ)-1)) (by fun_prop : Continuous fun p : V => p.2.1)).inter
      (isOpen_lt (by fun_prop : Continuous fun p : V => p.2.1) (continuous_const (y:=(b:ℝ)))))

theorem at_band (p q : V) (n : ℕ) {a b : ℝ} (e : a+b=1) :
    proj n (a • p+b • q)=a • proj n p+b • proj n q := by
  ext <;> simp [proj]
  linear_combination (n:ℝ)*e

theorem band_convex (n b : ℕ) : Convex ℝ (band n b) := by
  intro p u q v t r c d e
  have x : proj n p∈Metric.ball (0:Plane) (1/4) := by simpa using u.1
  have y : proj n q∈Metric.ball (0:Plane) (1/4) := by simpa using v.1
  refine ⟨?_,(convex_Ioo ((b:ℝ)-1) b) u.2 v.2 c d e⟩
  rw [at_band _ _ n e]
  simpa using (convex_ball (0:Plane) (1/4)) x y c d e

theorem bands (x : p∈band n b) (y : p∈band n i) : b=i := by
  have g : (b:ℝ) < i+1 := by linarith [x.2.1,y.2.2]
  have f : (i:ℝ) < b+1 := by linarith [y.2.1,x.2.2]
  norm_cast at g f
  omega

theorem band_sample (n b : ℕ) (a : ‖x‖<1/4) :
    point n x ((b:ℝ)-1/2)∈band n b := by
  refine ⟨by rwa [at_point],?_⟩
  dsimp [point];constructor <;> linarith

theorem band_nonempty (n b : ℕ) : (band n b).Nonempty :=
  ⟨_,band_sample n b (x:=0) (by norm_num)⟩

theorem compare (g : p∈band n b) (i : ℕ) :
    ((i:ℝ)<p.2.1 ↔ i<b) ∧ (p.2.1<(i:ℝ) ↔ ¬i<b) := by
  by_cases a : i<b
  · have e : (i:ℝ)+1≤b := by exact_mod_cast a
    have t : (i:ℝ)<p.2.1 := by linarith [g.2.1]
    simp [a,t,t.not_gt]
  have e : (b:ℝ)≤ i := by exact_mod_cast le_of_not_gt a
  have t := g.2.2.trans_le e
  simp [a,t,t.not_gt]

theorem Legal.real (f : Legal w n) : curve w=display n (Board.heights w) := by
  have := f.depth
  have g := f.width
  unfold N at g
  rw [curve,ite_eq_right (by omega),show w.length/2=n by omega]

theorem Legal.simple (f : Legal w n) : Simple (curve w) n := by
  rw [f.real]
  exact fun _ e _ d => off_center f.depth _ e d

theorem Legal.ink (f : Legal w n) : proj n '' curve w=Zone.ink n := by
  rw [f.real,trace_set]

end
end HardPetal.Angular
