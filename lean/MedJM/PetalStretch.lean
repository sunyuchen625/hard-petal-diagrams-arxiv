import PetalFan

namespace HardPetal.Petal
open AmbientTriangle Vertical Warp Set Board
noncomputable section

namespace Fan
variable {N i j : ℕ} {x y : Labels} {f : Fan} {t r : ℝ}

def slide (f : Fan) (N : ℕ) (x y : Labels) (w z c d : ℝ) :=
  (z=0 ∧ ∃ i<N, w=y (i+1) ∧ ∃ r, 0≤r ∧ r≤1 ∧
    c=blend r (x i) (x (i+1)) ∧ d=f.cross i r) ∨
  (0<z ∧ ∃ i<N, ∃ t, 0<t ∧ t<1 ∧ w=blend t (y i) (y (i+1)) ∧
    c=x i ∧ d=f.outerX i t)

theorem slide_safe (p : f.Ordered N x) (s : Row N y) : Safe (f.slide N x y) := by
  rintro w z c d e g (⟨k,i,h,rfl,r,a,b,rfl,rfl⟩|⟨k,i,h,t,a,b,rfl,rfl,rfl⟩)
    (⟨l,j,u,m,v,c,d,rfl,rfl⟩|⟨l,j,u,v,c,d,m,rfl,rfl⟩)
  · obtain rfl := s.of_succ h u m
    exact order_line (p.direction h).1 (p.direction h).2
  · linarith
  · linarith
  rcases lt_trichotomy (x i) (x j) with e|e|e
  · have w := p.rises h u e a.le b.le c.le d.le
    exact ⟨fun _ => w.le, fun _ => w⟩
  · obtain rfl := p.columns.uniq h u e
    obtain rfl := uniq_blend (neighbor p.size s h) m
    exact ⟨fun _ => le_rfl,fun j => (j.false).elim⟩
  exact ⟨fun g => (e.not_ge g).elim,fun g => (e.not_gt g).elim⟩

theorem open_tent (p : f.Ordered N x) (s : Row N y) (h : i<N) (a : 0≤t) (b : t≤3) :
    f.slide N x y (atStep (y i) (y (i+1)) t) (peak t) (x i) (atStep (f.a i) (f.b i) t) := by
  rcases a.eq_or_lt with e|l
  · obtain ⟨j,k,w⟩ := Board.pred h
    have v : f.a (j+1)=f.a i := by
      rcases (show j+1≤N from k).eq_or_lt with u|u
      · have g := w x p.columns
        rw [u,p.columns.seam] at g
        rw [u,p.start,p.columns.uniq h (by omega : 0<N) g.symm]
      rw [p.columns.uniq u h (w x p.columns)]
    rw [←e,step_zero,step_zero,peak_left le_rfl zero_le_one]
    refine .inl ⟨rfl,j,k,(w _ s).symm,1,by norm_num,le_rfl,?_,?_⟩
    · simp [blend,w _ p.columns]
    simp [cross,blend,v]
  rcases b.eq_or_lt with e|d
  · rw [e,step_end,step_end]
    exact .inl ⟨by norm_num [peak],i,h,rfl,0,le_rfl,zero_le_one,by simp [blend],
      by simp [cross,blend]⟩
  exact .inr ⟨by unfold peak;exact lt_min (lt_min l (by linarith)) zero_lt_one,
    i,h,t/3,by linarith,by linarith,rfl,rfl,rfl⟩


theorem stretch (p : f.Ordered N x) (s : Row N y) :
    Iso (compressed N x y) (f.spread N y) := by
  refine Wires.iso (d:=.X) (.finite (finite_Iio _) ?_) (slide_safe p s)
  intro i h
  refine .join (.join (.join (.X ?_) (.X ?_)) (.X ?_)) (.X ?_)
  · intro r l g
    rw [entry0,entry0,stay,show blend r 0 1=peak r by simp [peak_left l g,blend]]
    exact open_tent p s h l (by linarith)
  · intro r l g
    rw [entry1,entry1,stay,stay]
    simpa only [peak_mid l g] using open_tent (t:=1+r) p s h (by linarith) (by linarith)
  · intro r l g
    rw [entry2,entry2,stay,show blend r 0 1=peak (3-r) by simp [peak_right l g,blend]]
    exact open_tent (t:=3-r) p s h (by linarith) (by linarith)
  intro r l g
  rw [stay,stay]
  exact .inl ⟨rfl,i,h,rfl,r,l,g,rfl,rfl⟩

end Fan

end
end HardPetal.Petal
