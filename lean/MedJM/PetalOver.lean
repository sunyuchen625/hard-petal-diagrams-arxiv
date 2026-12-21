import PetalStretch

namespace HardPetal.Petal
open AmbientTriangle Vertical Warp Set Board
noncomputable section

namespace Fan
variable {N i j : ℕ} {x y : Labels} {f : Fan} {t r : ℝ}

/-- A rim must pass strictly over any nonincident radial strand
at every common horizontal coordinate. Indices on strands are
shifted by one, as in the manuscript's H_{i+1}. -/
def Above (f : Fan) (N : ℕ) (y : Labels) :=
  ∀ {i j : ℕ}, i<N → j<N → y (j+1)≠y i → y (j+1)≠y (i+1) →
    ∀ {t r}, 0<t → t<1 → 0≤r → r≤1 → f.outerX i t=f.cross j r →
      f.level j r < f.outerZ i t

def raise (f : Fan) (N : ℕ) (y : Labels) (u w z h : ℝ) :=
  (z=0 ∧ ∃ i<N, w=y (i+1) ∧ ∃ r, 0≤r ∧ r≤1 ∧ u=f.cross i r ∧ h=f.level i r) ∨
  (∃ i<N, ∃ t, 0<t ∧ t<1 ∧ u=f.outerX i t ∧ w=blend t (y i) (y (i+1)) ∧
    z=peak (3*t) ∧ h=f.outerZ i t)

theorem peak_pos (l : 0<t) (r : t<1) : 0<peak (3*t) := by
  unfold peak
  exact lt_min (lt_min (by linarith) (by linarith)) zero_lt_one

theorem separate (v : f.Above N y) (k : 2≤N) (s : Row N y)
    (a : i<N) (b : j<N) (l : 0<t) (m : t<1) (c : 0≤r) (d : r≤1)
    (e : f.cross j r=f.outerX i t) (w : y (j+1)=blend t (y i) (y (i+1))) :
    f.level j r<f.outerZ i t := by
  refine v a b ?_ ?_ l m c d e.symm
  · intro h
    have q : t=0 := uniq_blend (neighbor k s a) (by rw [←w,h];simp [blend])
    linarith
  intro h
  have q : t=1 := uniq_blend (neighbor k s a) (by rw [←w,h];simp [blend])
  linarith

theorem raise_safe (p : f.Ordered N x) (s : Row N y) (v : f.Above N y) :
    Safe (f.raise N y) := by
  rintro u w z g c d (⟨rfl,i,a,rfl,r,l,m,rfl,rfl⟩|⟨i,a,t,l,m,rfl,rfl,rfl,rfl⟩)
    (⟨rfl,j,b,h,o,k,n,e,rfl⟩|⟨j,b,o,k,n,e,h,rfl,rfl⟩)
  · obtain rfl := s.of_succ a b h
    have q : f.b i≠f.a (i+1) := by
      rcases (neighbor p.size p.columns a).lt_or_gt with q|q
      · exact ((p.direction a).1.mp q).ne
      exact ((p.direction a).2.mp q).ne.symm
    obtain rfl := uniq_blend q e
    exact ⟨fun _ => le_rfl,fun h => h.false.elim⟩
  · have g := separate v p.size s b a k n l m e h
    exact ⟨fun _ => g.le,fun _ => g⟩
  · have g := peak_pos l m
    exact ⟨fun t => (g.not_ge t).elim,fun t => (g.not_gt t).elim⟩
  obtain rfl := p.sameCap a b l.le m.le k.le n.le e
  obtain rfl := uniq_blend (neighbor p.size s a) h
  exact ⟨fun _ => le_rfl,fun t => t.false.elim⟩

end Fan

end
end HardPetal.Petal
