import CutUndo

namespace HardPetal.Petal.Fill.Cut
open AmbientTriangle Vertical Warp Set Board Roof
noncomputable section
variable {n i j k : ℕ} {d : Labels} {A B C X : V} {K U D : Set V}
  {x z r t s u δ : ℝ}

variable (p : Picture n K) (s : Row (2*n+1) p.paint.h)

def old : Germs n where
  d := p.d
  pencil := p.pencil
  h := p.paint.h
  row := s
  reach _ _ := 1
  pos _ _ _ _ := zero_lt_one
  rise i t := blend t (p.paint.l i-p.paint.h i) (p.paint.r i-p.paint.h (i+1))

theorem oldL (i : ℕ) : (old p s).out i 0=L n p.d p.paint i := by
  simp [Germs.out,Germs.point,old,L,polar,blend]

theorem oldR (i : ℕ) : (old p s).out i 1=R n p.d p.paint i := by
  simp [Germs.out,Germs.point,old,R,polar,blend]

theorem old_arms : (old p s).allArms=spokeSet n p.d p.paint := by
  rw [Germs.allArms,spokeSet]
  apply iUnion_congr; intro i
  apply iUnion_congr; intro _
  change arc _ ((old p s).out i 0) ∪ arc _ ((old p s).out i 1) = _
  rw [oldL,oldR,((old p s).point_zero i).1,((old p s).point_zero i).2]
  rfl

def centered (h : 1≤n) : Boundary n ((undo p.frame).apply '' K) where
  count := h
  g := old p s
  curve i := (undo p.frame).apply '' p.chain i
  simple i l := by
    have f := chain_image (undo p.frame) (of_cap (p.fills i l))
    rwa [undo_frame,undo_frame,←oldL p s,←oldR p s] at f
  apart i u j v a := by
    apply disjoint_left.mpr
    rintro _ ⟨_,⟨y,m,rfl⟩,rfl⟩ ⟨_,⟨z,k,rfl⟩,e⟩
    exact Roof.away (p.apart i u j v a) ((p.fills _ u).chain m) ((p.fills _ v).chain k)
      (Frame.view_eq e.symm)
  meet i l := by
    rw [oldL,oldR,old_arms]
    rintro _ ⟨y,m,rfl⟩ z k e
    have v : view y = view (p.frame.apply z) := by
      apply Frame.view_eq (m:=undo p.frame)
      rw [undo_frame]
      exact e
    obtain ⟨f,g⟩ := p.touch i l _ ((p.fills _ l).chain m) _ (mem_image_of_mem _ k) v
    refine ⟨by rw [f,undo_frame],?_⟩
    rcases g with u|u
    · exact .inl (by rw [u,undo_frame])
    exact .inr (by rw [u,undo_frame];rfl)
  trace := by
    refine (congrArg (fun L => (undo p.frame).apply '' L) p.trace).trans ?_
    simp only [image_union,undo_image,image_iUnion,old_arms]


end
end HardPetal.Petal.Fill.Cut
