import CutRadius

namespace HardPetal.Petal.Fill.Cut
open AmbientTriangle Vertical Warp Set Board Roof
noncomputable section
variable {n i j k : ℕ} {d : Labels} {A B C X : V} {K U D : Set V}
  {x z r t s u δ : ℝ}

namespace Boundary
variable {p : Boundary n K}

def tail (p : Boundary n K) (i : ℕ) (t δ : ℝ) :=
  p.g.arm i t δ (p.g.reach i t)

def long (p : Boundary n K) (i : ℕ) (δ : ℝ) :=
  p.tail i 0 δ ∪ p.curve i ∪ p.tail i 1 δ

def both (p : Boundary n K) (i : ℕ) (δ : ℝ) :=
  Roof.outline (p.g.point i 0 δ) (p.g.point i 1 δ) (p.long i δ)

theorem Clear.tail_mem (h : Clear p δ) (a : i<2*n+1) (b : Tip t) (e : A∈p.tail i t δ) :
    ∃ r∈Icc δ (p.g.reach i t), A=p.g.point i t r :=
  (p.g.arm_mem (h.below _ a _ b)).mp e

theorem Clear.tip_edge (h : Clear p δ) (a : i<2*n+1) (b : Tip t) :
    Plain (p.g.point i t δ) (p.g.out i t) (p.tail i t δ) := by
  refine .edge _ _ (fun e => ?_) True.intro
  exact (h.below _ a _ b).ne
    (Germs.tips p.count a a b b e h.pos (p.g.pos _ a _ b).le).2.1

theorem Clear.tip_far (h : Clear p δ) (a : i<2*n+1) (b : j<2*n+1)
    (v : Tip t) (w : Tip u) (f : A∈p.tail i t δ) (g : B∈p.tail j u δ)
    (e : view A=view B) : i=j ∧ t=u := by
  obtain ⟨r,c,rfl⟩ := h.tail_mem a v f
  obtain ⟨s,d,rfl⟩ := h.tail_mem b w g
  obtain ⟨x,_,y⟩ := Germs.tips p.count a b v w e (h.pos.trans_le c.1) (h.pos.le.trans d.1)
  exact ⟨x,y⟩

theorem Clear.old_edge (h : Clear p δ) (a : i<2*n+1) (b : j<2*n+1) (w : Tip t)
    (f : A∈p.curve i) (g : B∈p.tail j t δ) (e : view A=view B) :
    i=j ∧ A=B ∧ B=p.g.out j t := by
  obtain ⟨r,⟨c,d⟩,rfl⟩ := h.tail_mem b w g
  obtain ⟨x,y,z⟩ := p.meets a b w (h.pos.le.trans c) d f e
  exact ⟨x,z,by rw [y];rfl⟩

theorem Clear.chain (h : Clear p δ) (a : i<2*n+1) :
    Plain (p.g.point i 0 δ) (p.g.point i 1 δ) (p.long i δ) := by
  have f := h.tip_edge a (show Tip 0 from .inl rfl)
  have g : Plain (p.g.out i 1) (p.g.point i 1 δ) (p.tail i 1 δ) := by
    have w := h.tip_edge a (show Tip 1 from .inr rfl)
    rw [tail,Germs.arm,arc,segment_symm]
    exact .edge _ _ w.different.symm True.intro
  refine .append (.append f (p.simple i a) ?_) g ?_
  · intro x t y u e
    have v := (h.old_edge a a (.inl rfl) u t e.symm).2
    exact ⟨v.1.symm,v.2⟩
  rintro x (t|t) y u e
  · exact (zero_ne_one (h.tip_far a a (.inl rfl) (.inr rfl) t u e).2).elim
  have v := (h.old_edge a a (.inr rfl) t u e).2
  exact ⟨v.1,v.1.trans v.2⟩

end Boundary

end
end HardPetal.Petal.Fill.Cut
