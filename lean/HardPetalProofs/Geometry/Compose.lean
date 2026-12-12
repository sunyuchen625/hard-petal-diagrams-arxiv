import ChartMove
namespace AmbientTriangle
noncomputable section
open Set
theorem invLevel (H : W ≃ₜ W) (h : ∀u,(H u).1=u.1) (u : W) : (H.symm u).1=u.1 := by
  simpa using (h (H.symm u)).symm
theorem splitTime (H : W ≃ₜ W) (h : ∀u,(H u).1=u.1) (t : ℝ) (p : V) :
    (t,(H (t,p)).2)=H (t,p) := Prod.ext (h (t,p)).symm rfl
def slice (H : W ≃ₜ W) (h : ∀u,(H u).1=u.1) (t : ℝ) : V≃ₜ V where
  toFun p := (H (t,p)).2
  invFun p := (H.symm (t,p)).2
  left_inv p := by dsimp only; rw [splitTime H h]; exact congrArg Prod.snd (H.symm_apply_apply _)
  right_inv p := by dsimp only; rw [splitTime H.symm (invLevel H h)]; exact congrArg Prod.snd (H.apply_symm_apply _)
  continuous_toFun := continuous_snd.comp (H.continuous.comp (continuous_const.prodMk continuous_id))
  continuous_invFun := continuous_snd.comp (H.symm.continuous.comp (continuous_const.prodMk continuous_id))
def RelMove.flip {R A B} (h : RelMove R A B) : RelMove R B A where
  H := h.H.symm
  level := invLevel _ h.level
  forward := h.backward
  backward := h.forward
  start p := h.H.symm_apply_eq.mpr (h.start p).symm
  fixed t p hp := h.H.symm_apply_eq.mpr (h.fixed t p hp).symm
  finish := by
    let g := slice h.H h.level 1
    change g.symm '' B=A
    have eq : g '' A=B := h.finish
    rw [←eq,Set.image_image]; simp
def RelMove.comp {R A B C} (h : RelMove R A B) (g : RelMove R B C) : RelMove R A C where
  H := h.H.trans g.H
  level u := (g.level _).trans (h.level _)
  forward := g.forward.pre h.forward
  backward := h.backward.pre g.backward
  start p := by change g.H (h.H (0,p))=_; rw [h.start,g.start]
  fixed t p hp := by change g.H (h.H (t,p))=_; rw [h.fixed _ _ hp,g.fixed _ _ hp]
  finish := by
    have eq (p : V) : (g.H (h.H (1,p))).2=(g.H (1,(h.H (1,p)).2)).2 := by rw [splitTime h.H h.level]
    change (fun p=>(g.H (h.H (1,p))).2) '' A = C
    simp_rw [eq]
    rw [←Set.image_image (g := fun p=>(g.H (1,p)).2) (f := fun p=>(h.H (1,p)).2),h.finish,g.finish]
theorem RelMove.fixedUnion {R A B} (h : RelMove R A B) :
    (fun p=>(h.H (1,p)).2) '' (R∪A) = R∪B := by
  rw [Set.image_union,h.finish]
  congr 1
  exact Set.image_congr (fun p hp=>congrArg Prod.snd (h.fixed 1 p hp)) |>.trans (Set.image_id R)
end
end AmbientTriangle
