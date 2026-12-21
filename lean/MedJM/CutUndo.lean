import CutReal

namespace HardPetal.Petal.Fill.Cut
open AmbientTriangle Vertical Warp Set Board Roof
noncomputable section
variable {n i j k : ℕ} {d : Labels} {A B C X : V} {K U D : Set V}
  {x z r t s u δ : ℝ}

/-- Move an old framed picture back to its centered chart. -/
def undo (m : Frame) : Frame where
  scale := m.scale⁻¹
  x := -(m.scale⁻¹*m.x)
  z := -(m.scale⁻¹*m.z)
  pos := inv_pos.mpr m.pos

theorem undo_frame (m : Frame) (A : V) : (undo m).apply (m.apply A)=A := by
  have a := m.pos.ne'
  simp [Frame.apply,undo,mul_add,inv_mul_cancel_left₀ a]

theorem frame_undo (m : Frame) (A : V) : m.apply ((undo m).apply A)=A := by
  have a := m.pos.ne'
  simp [Frame.apply,undo,mul_add,mul_inv_cancel_left₀ a]

theorem chain_image (m : Frame) (p : Plain A B U) :
    Plain (m.apply A) (m.apply B) (m.apply '' U) := by
  induction p with
  | edge _ _ n =>
    rw [Frame.segment]
    exact .edge _ _ (fun k => n (Frame.view_eq k)) True.intro
  | @append _ _ c _ _ _ _ w i j =>
    rw [image_union]
    refine .append i j ?_
    rintro _ ⟨x,u,rfl⟩ _ ⟨y,v,rfl⟩ k
    have z := w _ u _ v (Frame.view_eq k)
    exact ⟨congrArg m.apply z.1,congrArg m.apply (show x=c from z.2)⟩

theorem undo_image (m : Frame) (U : Set V) :
    (undo m).apply '' (m.apply '' U)=U := by
  rw [image_image]
  simp [undo_frame]

theorem reverse_image (m : Frame) (U : Set V) :
    m.apply '' ((undo m).apply '' U)=U := by
  rw [image_image]
  simp [frame_undo]


end
end HardPetal.Petal.Fill.Cut
