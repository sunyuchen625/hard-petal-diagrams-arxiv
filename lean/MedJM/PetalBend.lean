import BoardTargets
import BoardThirds

namespace HardPetal.Petal
open AmbientTriangle Vertical Warp Set Board
noncomputable section

variable {N i j : ℕ} {x y : Labels}

theorem neighbor (h : 2≤N) (p : Row N x) (a : i<N) : x i≠x (i+1) := by
  intro e
  rcases (show i+1≤N from a).eq_or_lt with l|l
  · rw [l,p.seam] at e
    have := p.uniq a (by omega : 0<N) e
    omega
  have := p.uniq a l e
  omega

def compressed (N : ℕ) (x y : Labels) := ⋃ i∈slots N,
  tent (x i) (y i) (y (i+1)) ∪ flat (x i) (x (i+1)) (y (i+1))

def bends (N : ℕ) (x y : Labels) (w z a b : ℝ) :=
  z=0 ∧ a=b ∨ ∃ i<N, w=x i ∧ 0≤z ∧ z≤1 ∧ b=squeeze (y i) (y (i+1)) z a

theorem bend_safe (p : Row N x) (y : Labels) : Safe (bends N x y) := by
  rintro w z a b c d e f
  by_cases g : z=0
  · have t {i j} : bends N x y w z i j → i=j := by
      rintro (⟨_,h⟩|⟨k,_,_,_,_,rfl⟩)
      · exact h
      simp [squeeze,g,blend]
    rw [t e,t f];exact ⟨id,id⟩
  obtain ⟨i,l,rfl,u,v,h⟩ := e.resolve_left (fun q => g q.1)
  obtain ⟨j,k,m,_,_,r⟩ := f.resolve_left (fun q => g q.1)
  obtain rfl := p.uniq l k m
  exact shrink_safe (x i) _ _ _ _ _ _ _ _ (.inr ⟨rfl,u,v,h⟩) (.inr ⟨rfl,u,v,r⟩)

theorem bend_board (p : Row N x) (y : Labels) : Iso (board N x y) (compressed N x y) := by
  refine Wires.iso (d:=.Y) (.finite (finite_Iio _) ?_) (bend_safe p y)
  intro i hi
  refine .join (.join (.join (.Y ?_) (.Y ?_)) (.Y ?_)) (.Y ?_)
  all_goals
    intro r l k
    simp only [stay]
  all_goals try exact .inl ⟨rfl,rfl⟩
  all_goals
    refine .inr ⟨i,hi,rfl,?_,?_,?_⟩ <;> first | unfold squeeze atStep blend;ring | simp [blend,l,k]

end
end HardPetal.Petal
