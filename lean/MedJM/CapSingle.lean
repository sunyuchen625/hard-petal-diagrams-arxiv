import CapSpokes

namespace HardPetal.Petal.Fill
open AmbientTriangle Vertical Warp Set Board
noncomputable section
variable {n i j k : ℕ} {t r : ℝ} {y : Labels} {A B C : V} {F U D E : Set V}

variable {K : Set V} {a b : V} {m : Frame}

theorem Frame.view_eq (h : view (m.apply a)=view (m.apply b)) : view a=view b := by
  simp only [view,Frame.apply,Prod.mk.injEq,add_right_inj] at h
  exact Prod.ext (mul_left_cancel₀ m.pos.ne' h.1) (mul_left_cancel₀ m.pos.ne' h.2)

def Picture.center (p : Picture n K) := (p.frame.z,p.frame.x+p.frame.scale*n)

theorem Picture.outer (p : Picture n K)
    (l : i<2*n+1) (u : a∈p.chain i) (k : b∈K) (e : view a=view b) : a=b := by
  have c := p.fills i l
  rw [p.trace] at k
  rcases k with v|v
  · exact (p.touch i l a (c.chain u) b v e).1
  obtain ⟨j,m,w⟩ := mem_iUnion₂.mp v
  by_cases f : i=j
  · subst j
    exact c.single (c.chain u) (c.chain w) e
  exact False.elim (disjoint_left.mp (p.apart i l j m f)
    ⟨a,c.chain u,e⟩ (mem_image_of_mem _ ((p.fills _ m).chain w)))

theorem Picture.single (p : Picture n K) (h : 1≤n)
    (u : a∈K) (v : b∈K) (e : view a=view b) (f : view a≠p.center) : a=b := by
  have s := p.trace ▸ u
  have t := p.trace ▸ v
  rcases s with ⟨c,g,rfl⟩|s
  · rcases t with ⟨d,k,rfl⟩|t
    · have j : c.1≠n := by
        intro w
        obtain ⟨i,l,y⟩ := mem_iUnion₂.mp g
        obtain ⟨_,_,_,_,_,_,_,m⟩ := spoke_ray h l p.pencil y
        exact f (by simp [view,Frame.apply,center,m w,w])
      exact congrArg p.frame.apply (spokes_single h p.pencil g k (Frame.view_eq e) j)
    obtain ⟨_,k,y⟩ := mem_iUnion₂.mp t
    exact (p.outer k y u e.symm).symm
  obtain ⟨_,k,y⟩ := mem_iUnion₂.mp s
  exact p.outer k y v e

end
end HardPetal.Petal.Fill
