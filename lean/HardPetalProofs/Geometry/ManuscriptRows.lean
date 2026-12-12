import PaperCoordinates
namespace AmbientTriangle
noncomputable section
open Set
/-- Transport a relative move by a time-independent ambient PL chart. -/
def RelMove.transport {R A B} (h : RelMove R A B) (d : Chart) :
    RelMove (d.map '' R) (d.map '' A) (d.map '' B) where
  H := ((liftSpace d.map.symm).trans h.H).trans (liftSpace d.map)
  level u := h.level ((liftSpace d.map.symm) u)
  forward := d.forward.pre (h.forward.pre d.backward)
  backward := d.forward.pre (h.backward.pre d.backward)
  start p := by
    change (liftSpace d.map) (h.H (0,d.map.symm p))=_
    rw [h.start]; exact Prod.ext rfl (d.map.apply_symm_apply _)
  fixed t p hp := by
    obtain ⟨q,hq,rfl⟩ := hp
    change (liftSpace d.map) (h.H (t,d.map.symm (d.map q)))=_
    rw [d.map.symm_apply_apply,h.fixed _ _ hq]; rfl
  finish := by
    ext p; constructor
    · rintro ⟨_,⟨q,hq,rfl⟩,rfl⟩
      refine ⟨(h.H (1,q)).2,h.finish.subset (Set.mem_image_of_mem _ hq),?_⟩
      change d.map _=d.map (h.H (1,d.map.symm (d.map q))).2
      rw [d.map.symm_apply_apply]
    · rintro ⟨b,hb,rfl⟩
      rw [←h.finish] at hb
      obtain ⟨a,ha,rfl⟩ := hb
      refine ⟨d.map a,⟨a,ha,rfl⟩,?_⟩
      change d.map (h.H (1,d.map.symm (d.map a))).2 = d.map _
      rw [d.map.symm_apply_apply]
end
end AmbientTriangle
namespace ReturnGrid
noncomputable section
open AmbientTriangle Set
def manuscriptChart : Chart := boxChart ⟨0,0,0⟩ 1 4 (by decide) (by decide)
theorem manuscriptChart_apply (x y z : ℝ) : manuscriptChart.map (x,y,z)=(x,y/4,z) := by
  change (unitCoord (0:ℤ) (1:ℤ) x,unitCoord (0:ℤ) (4:ℤ) y,z-(0:ℤ))=_
  norm_num [unitCoord,div_eq_inv_mul]
theorem rowEndpoints {k : ℤ} (b : Branch) :
    let l := layout k b
    let N : ℤ := 2*l.n+1
    (l.X=N+1 ∧ l.Y=N+2) ∧
    manuscriptChart.map (point (outerSpine l true).a) = ((l.X:ℝ),(N:ℝ)-1,(l.h:ℝ)) ∧
    manuscriptChart.map (point (outerSpine l true).b) = ((l.X:ℝ),(3/4:ℝ),(l.h:ℝ)) ∧
    manuscriptChart.map (point (outerSpine l false).a) = ((l.Y:ℝ),(N:ℝ)-7/4,(l.g:ℝ)) ∧
    manuscriptChart.map (point (outerSpine l false).b) = ((l.Y:ℝ),(0:ℝ),(l.g:ℝ)) := by
  simp [point,outerSpine,manuscriptChart_apply,Layout.X,Layout.Y,Layout.u,Layout.top]
  <;> (repeat' constructor) <;> push_cast <;> ring
end
end ReturnGrid
