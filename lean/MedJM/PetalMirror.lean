import PetalReflection

namespace HardPetal.Petal
open AmbientTriangle Vertical Warp Set Board
noncomputable section

variable {n i j k : ℕ} {t r : ℝ} {y : Labels}

theorem other_lane (s : Bool) : 2-fromLane s=fromLane (!s) := by
  cases s <;> norm_num [fromLane]

theorem mirror_tile (s : Bool) (t : ℝ) : reflectX '' tile t s=tile t (!s) := by
  simp only [tile,bar,image_union,x_line _ _,reflectX,other_lane]

theorem mirror_gap (a b : ℝ) : reflectX '' gap a b=gap a b := by
  simp only [Warp.gap,rail,image_union,x_line _ _,reflectX,sub_zero,sub_self];exact union_comm ..

theorem mirror_clasp (a b : ℝ) : reflectX '' close a b=close a b := by
  simp only [close,Gate.bridge,rail,image_union,x_line _ _,reflectX,sub_zero,sub_self]
  exact union_comm ..

theorem mirror_route (a b : ℝ) (i : ℕ) (w : List Bool) :
    reflectX '' route b a (centers i w)=route b a (centers i (w.map (!·))) := by
  induction w generalizing a i with
  | nil => exact mirror_gap ..
  | cons t w ih => simp only [List.map_cons,centers,route,image_union,mirror_gap,mirror_tile,ih]

theorem reflected (k : ℕ) (b : Bool) :
    reflectX '' Torus.target (2*k+1) b=Torus.target (2*k+1) (!b) := by
  rw [Torus.target,Torus.target,Torus.curve_range,Torus.curve_range,Warp.closed,
    Warp.closed,image_union,mirror_clasp,mirror_route,List.map_replicate,List.length_replicate,List.length_replicate]

theorem complement_torus {p : Word} (v : IsPetalWord p) (k : ℕ) (b : Bool)
    (h : Iso (curve p) (Torus.target (2*k+1) b)) :
    Iso (curve (compWord p)) (Torus.target (2*k+1) (!b)) := by
  rw [←reflected]
  exact (mirror v).trans (h.transport (compact_poly (poly_curve p)) flip_x)

theorem mirrored_pair (h : 1≤k) :
    Iso (curve (compWord (linearWord (2*k)))) (curve (linearWord (2*k+1))) ∧
    Iso (curve (compWord (linearWord (2*k+1)))) (curve (linearWord (2*k))) := by
  obtain ⟨a,b,_⟩ := torus h
  exact ⟨(complement_torus (linearWord_isPetalWord _) k true a).trans b.symm,
    (complement_torus (linearWord_isPetalWord _) k false b).trans a.symm⟩

end
end HardPetal.Petal
