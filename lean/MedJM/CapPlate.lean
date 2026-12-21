import CapLoop

namespace HardPetal.Petal.Fill
open AmbientTriangle Vertical Warp Set Board
noncomputable section
variable {n i j k : ℕ} {t r : ℝ} {y : Labels} {A B C : V} {F U D E : Set V}

open PetalProjection

private abbrev o : V := (0,0,0)
private abbrev x : V := (1,0,0)
private abbrev z : V := (0,0,1)
private abbrev w : V := (1,0,1)

private theorem diag : Seam (convexTri z x w) (convexTri o x z) (arc z x) := by
  rintro _ ⟨a,b,c,l,m,n,h,rfl⟩ _ ⟨d,e,f,s,t,u,p,rfl⟩ g
  simp [o,x,z,w,view] at g
  have v : c=0 := by linarith
  subst c
  simp [o,x,z,w] at g ⊢
  constructor
  · exact g.symm
  apply interp.mpr
  exact ⟨b,m,by linarith,by simp [blend];linarith⟩

private theorem upper : Cap z x (arc z w∪arc w x) (arc z w∪arc w x∪convexTri z x w) := by
  refine .node (C:=w) (by norm_num [area,z,x,w]) (.edge (by simp [view]))
    (.edge (by simp [view])) ?_ ?_ ?_
  · intro a p b q g
    obtain ⟨r,_,_,rfl⟩ := interp.mp p
    obtain ⟨s,_,_,rfl⟩ := interp.mp q
    simp [view,blend,w] at g ⊢
    grind
  · intro a p b q g
    obtain ⟨i,j,k,l,m,n,h,rfl⟩ := q
    refine ⟨?_,p⟩
    obtain ⟨r,_,_,rfl⟩ := interp.mp p
    simp [view,blend,z,w,x] at g ⊢
    grind
  intro a p b q g
  obtain ⟨i,j,k,l,m,n,h,rfl⟩ := q
  refine ⟨?_,p⟩
  obtain ⟨r,_,_,rfl⟩ := interp.mp p
  simp [view,blend,z,w,x] at g ⊢
  grind

private theorem inside_upper :
    arc z w∪arc w x∪convexTri z x w ⊆ convexTri z x w := by
  rintro p ((m|m)|m)
  · obtain ⟨a,b,u,v,j,k,h,rfl⟩ := tri_edge z w x m
    exact ⟨a,u,b,v,k,j,by linarith,by ac_rfl⟩
  · obtain ⟨a,b,u,v,j,k,h,rfl⟩ := tri_edge w x z m
    exact ⟨u,b,a,k,j,v,by linarith,by ac_rfl⟩
  exact m

private theorem bottom : Cap o x (arc o z ∪ (arc z w ∪ arc w x))
    (arc o z ∪ (arc z w∪arc w x∪convexTri z x w) ∪ convexTri o x z) := by
  refine .node (C:=z) (by norm_num [area,o,z,x]) (.edge (by simp [view])) upper ?_ ?_ ?_
  · intro a l b k g
    obtain ⟨p,q,s,r,t,u,h,rfl⟩ := inside_upper k
    obtain ⟨i,_,_,rfl⟩ := interp.mp l
    simp [view,blend,x,w,z] at g ⊢
    grind
  · intro a l b k g
    obtain ⟨p,q,s,r,t,u,h,rfl⟩ := k
    refine ⟨?_,l⟩
    obtain ⟨i,_,_,rfl⟩ := interp.mp l
    simp [view,blend,x,z,o] at g ⊢
    grind
  exact fun a l b k g => diag a (inside_upper l) b k g

theorem square : Loop (plate 0 1 0) := by
  refine ⟨_,_,_,_,bottom,?_,?_⟩
  · intro e
    have h : z∈arc o z ∪ (arc z w∪arc w x) := .inl (right_mem_segment ..)
    rw [e] at h
    obtain ⟨s,_,_,d⟩ := interp.mp h
    simp [blend,z] at d
  change arc o x∪arc o z∪arc x w∪arc z w=_
  rw [show arc w x=arc x w from segment_symm ..]
  ac_rfl

end
end HardPetal.Petal.Fill
