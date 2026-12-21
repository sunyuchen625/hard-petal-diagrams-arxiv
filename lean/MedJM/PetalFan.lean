import PetalBend

namespace HardPetal.Petal
open AmbientTriangle Vertical Warp Set Board
noncomputable section

/-- The four labels are the two ends of the projected outer side
of each petal. The vertical coordinate in space is y. -/
structure Fan where
  a : Labels
  b : Labels
  u : Labels
  v : Labels

namespace Fan
variable {N i j : ℕ} {x y : Labels} {f : Fan}
def cross (f : Fan) (i : ℕ) (r : ℝ) := blend r (f.b i) (f.a (i+1))
def level (f : Fan) (i : ℕ) (r : ℝ) := blend r (f.v i) (f.u (i+1))
def outerX (f : Fan) (i : ℕ) (t : ℝ) := blend t (f.a i) (f.b i)
def outerZ (f : Fan) (i : ℕ) (t : ℝ) := blend t (f.u i) (f.v i)

def angled (u v a b : ℝ) :=
  arc (u,a,0) (atStep u v 1,atStep a b 1,1) ∪
  arc (atStep u v 1,atStep a b 1,1) (atStep u v 2,atStep a b 2,1) ∪
  arc (v,b,0) (atStep u v 2,atStep a b 2,1)

def spread (f : Fan) (N : ℕ) (y : Labels) := ⋃ i∈slots N,
  angled (f.a i) (f.b i) (y i) (y (i+1)) ∪ flat (f.b i) (f.a (i+1)) (y (i+1))

def rim (f : Fan) (y : Labels) (i : ℕ) :=
  arc (f.a i,y i,f.u i) (f.b i,y (i+1),f.v i)
def crossing (f : Fan) (y : Labels) (i : ℕ) :=
  arc (f.b i,y (i+1),f.v i) (f.a (i+1),y (i+1),f.u (i+1))

def shape (f : Fan) (N : ℕ) (y : Labels) := ⋃ i∈slots N, f.rim y i ∪ f.crossing y i

structure Ordered (f : Fan) (N : ℕ) (x : Labels) : Prop where
  size : 2≤N
  columns : Row N x
  start : f.a N=f.a 0
  edge : f.u N=f.u 0
  rises : ∀ {i j}, i<N → j<N → x i<x j →
    ∀ {t r}, 0≤t → t≤1 → 0≤r → r≤1 → f.outerX i t < f.outerX j r

namespace Ordered
variable (p : f.Ordered N x)
include p

theorem sameCap {t r : ℝ} (h : i<N) (g : j<N)
    (a : 0≤t) (b : t≤1) (c : 0≤r) (d : r≤1)
    (e : f.outerX i t=f.outerX j r) : i=j := by
  rcases lt_trichotomy (x i) (x j) with k|k|k
  · exact ((p.rises h g k a b c d).ne e).elim
  · exact p.columns.uniq h g k
  exact ((p.rises g h k c d a b).ne e.symm).elim

theorem direction (h : i<N) :
    (x i<x (i+1) ↔ f.b i<f.a (i+1)) ∧ (x (i+1)<x i ↔ f.a (i+1)<f.b i) := by
  obtain ⟨j,m,y⟩ := Board.next h
  have e : f.a (i+1)=f.a j := by
    rcases (show i+1≤N from h).eq_or_lt with t|t
    · have k := y x p.columns
      rw [t,p.columns.seam] at k
      rw [t,p.start,p.columns.uniq m (by omega : 0<N) k.symm]
    · rw [p.columns.uniq t m (y _ p.columns)]
  have ne := neighbor p.size p.columns h
  rw [y _ p.columns] at ne ⊢
  rw [e]
  rcases ne.lt_or_gt with v|v
  · have k := p.rises h m v (by norm_num) (le_refl 1) le_rfl (by norm_num)
    simp only [outerX,blend] at k
    simp at k
    exact ⟨iff_of_true v k,iff_of_false v.not_gt k.not_gt⟩
  have k := p.rises m h v le_rfl (by norm_num) (by norm_num) (le_refl 1)
  simp [outerX,blend] at k
  exact ⟨iff_of_false v.not_gt k.not_gt,iff_of_true v k⟩

end Ordered
end Fan

end
end HardPetal.Petal
