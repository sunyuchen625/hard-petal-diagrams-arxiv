import PetalResults
import HardPetal.Mirror

namespace HardPetal.Petal
open AmbientTriangle Vertical Warp Set Board
noncomputable section

variable {n i j k : ℕ} {t r : ℝ} {y : Labels}

variable {p q : Word}

/-- Reflection in a plane of constant height. -/
def reflectY (c : ℝ) (p : V) : V := (p.1,c-p.2.1,p.2.2)
def reflectX (p : V) : V := (2-p.1,p.2.1,p.2.2)

theorem y_line (c : ℝ) : lineMap (reflectY c) := by
  apply linear;intros;simp [blend,reflectY];ring

theorem x_line : lineMap reflectX := by
  apply linear;intros;simp [blend,reflectX];ring

def flip_x : Chart :=
  ⟨⟨⟨reflectX,reflectX,by intro x;simp [reflectX],by intro x;simp [reflectX]⟩,
    by unfold reflectX;fun_prop,by unfold reflectX;fun_prop⟩,
    ⟨PL.time,(PL.c 2).sub PL.x,PL.y,PL.z⟩,⟨PL.time,(PL.c 2).sub PL.x,PL.y,PL.z⟩⟩

theorem reflect_height (h : IsPetalWord p) (i : ℕ) :
    heights (compWord p) i = p.length-1-heights p i := by
  have a := Nat.mod_lt i h.2.1
  have b := h.getElem_lt _ a
  simp only [heights,compWord,List.length_map]
  rw [getElem!_pos _ _ (by rwa [List.length_map]),getElem!_pos p _ a,
    List.getElem_map,Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one]

theorem complement (v : IsPetalWord p) :
    curve (compWord p) = reflectY (p.length-1) '' curve p := by
  unfold curve
  rw [compWord_length]
  split
  · next h =>
    rw [h]
    norm_num [plate,flat,pin,image_union,y_line _ _ _,reflectY]
  simp only [display,petal,Set.image_iUnion,image_union,outArm,inArm,Fan.rim,leaf,
    root,apex,y_line _ _ _,reflectY,reflect_height v]

theorem switch_axis {U : Set V} (p : Poly U) (c : ℝ) :
    Iso (reflectY c '' U) (reflectX '' U) := by
  have a := linear_poly (y_line c) p
  have b := rotate180 c a
  have k := b.trans (translateX 0 (2-c) (linear_poly (rev_line c) a))
  have w : (fun x => shift 0 (2-c) (rev c (reflectY c x)))=reflectX := by
    funext x;simp [rev,shift,reflectY,reflectX]
  rw [image_image,image_image,w] at k
  exact k

theorem mirror (h : IsPetalWord p) :
    Iso (curve (compWord p)) (reflectX '' curve p) := by
  rw [complement h];exact switch_axis (poly_curve p) _

end
end HardPetal.Petal
