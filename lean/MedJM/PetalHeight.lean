import PetalOver

namespace HardPetal.Petal
open AmbientTriangle Vertical Warp Set Board
noncomputable section

namespace Fan
variable {N i j : ℕ} {x y : Labels} {f : Fan} {t r : ℝ}

theorem rim_trace (p : f.Ordered N x) (s : Row N y) (h : i<N) (l : 0≤t) (k : t≤3) :
    f.raise N y (atStep (f.a i) (f.b i) t) (atStep (y i) (y (i+1)) t)
      (peak t) (atStep (f.u i) (f.v i) t) := by
  rcases l.eq_or_lt with d|a
  · rw [←d,step_zero,step_zero,step_zero,peak_left le_rfl zero_le_one]
    obtain ⟨j,m,w⟩ := Board.pred h
    have b : f.a (j+1)=f.a i ∧ f.u (j+1)=f.u i := by
      rcases (show j+1≤N from m).eq_or_lt with u|u
      · have g := w x p.columns
        rw [u,p.columns.seam] at g
        rw [u,p.start,p.edge,p.columns.uniq h (by omega : 0<N) g.symm]
        exact ⟨rfl,rfl⟩
      rw [p.columns.uniq u h (w x p.columns)]
      exact ⟨rfl,rfl⟩
    exact .inl ⟨rfl,j,m,(w y s).symm,1,zero_le_one,le_rfl,by simp [cross,blend,b.1],
      by simp [level,blend,b.2]⟩
  rcases k.eq_or_lt with d|b
  · rw [d,step_end,step_end,step_end]
    exact .inl ⟨by norm_num [peak],i,h,rfl,0,le_rfl,zero_le_one,by simp [cross,blend],
      by simp [level,blend]⟩
  exact .inr ⟨i,h,t/3,by linarith,by linarith,rfl,rfl,by rw [show 3*(t/3)=t by ring],rfl⟩

theorem heights (p : f.Ordered N x) (s : Row N y) (v : f.Above N y) :
    Iso (f.spread N y) (f.shape N y) := by
  refine Wires.iso (d:=.Z) (.finite (finite_Iio _) ?_) (raise_safe p s v)
  intro i h
  refine .join ?_ (.Z ?_)
  · rw [rim,thirds3]
    refine .join (.join (.Z ?_) (.Z ?_)) (.Z ?_)
    · intro r l g
      rw [entry0,entry0,entry0,show blend r 0 1=peak r by simp [blend,peak_left l g]]
      exact rim_trace p s h l (by linarith)
    · intro r l g
      rw [entry1,entry1,entry1,stay]
      simpa only [peak_mid l g] using rim_trace (t:=1+r) p s h (by linarith) (by linarith)
    intro r l g
    rw [entry2,entry2,entry2,show blend r 0 1=peak (3-r) by simp [blend,peak_right l g]]
    exact rim_trace (t:=3-r) p s h (by linarith) (by linarith)
  intro r l g
  rw [stay,stay]
  exact .inl ⟨rfl,i,h,rfl,r,l,g,rfl,rfl⟩

theorem ambient (p : f.Ordered N x) (s : Row N y) (v : f.Above N y) :
    Iso (board N x y) (f.shape N y) :=
  (bend_board p.columns y).trans ((stretch p s).trans (heights p s v))

end Fan

end
end HardPetal.Petal
