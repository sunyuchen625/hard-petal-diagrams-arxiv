import DiskMap

/-! Matching the annuli after cutting. Normalize the outer boundary
coordinate and start the inner coordinate at the chosen cut point.
A bounded displacement gives a joint PL interpolation. -/
namespace HardPetal.Annulus
open AmbientTriangle AmbientTriangle.Disk Fill
noncomputable section

structure Data where
  phi : ℝ ≃o ℝ
  low : phi (-1) = -1
  high : phi 1 = 1
  finite : Polyhedral (fun u => phi u.2.1)
  back : Polyhedral (fun u => phi.symm u.2.1)

def Data.inv (d : Data) : Data :=
  ⟨d.phi.symm,d.phi.symm_apply_eq.mpr d.low.symm,
    d.phi.symm_apply_eq.mpr d.high.symm,d.back,d.finite⟩

def slide (d : Data) (h x : ℝ) := max (x-h) (min (x+h) (d.phi x))

theorem slide_le (d : Data) (x y : ℝ) {h : ℝ} (a : 0 ≤ h) :
    slide d h x ≤ y ↔ x ≤ slide d.inv h y := by
  simp only [slide,Data.inv,max_le_iff,min_le_iff,le_max_iff,le_min_iff,
    OrderIso.le_symm_apply]
  grind

theorem le_slide (d : Data) (x y : ℝ) {h : ℝ} (a : 0 ≤ h) :
    y ≤ slide d h x ↔ slide d.inv h y ≤ x := (slide_le d.inv y x a).symm

theorem cancel (d : Data) (x : ℝ) {h : ℝ} (a : 0 ≤ h) :
    slide d.inv h (slide d h x) = x :=
  le_antisymm ((le_slide d x _ a).mp le_rfl) ((slide_le d x _ a).mp le_rfl)

theorem fixed (d : Data) {x h : ℝ} (a : 0 ≤ h) (b : |x|=1) : slide d h x = x := by
  have e : d.phi x=x := by
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp b with rfl|rfl
    · exact d.high
    · exact d.low
  rw [slide,e,min_eq_right (le_add_of_nonneg_right a),max_eq_right (sub_le_self _ a)]

theorem stays (d : Data) {x h : ℝ} (a : 0 ≤ h) (b : |x|≤1) : |slide d h x| ≤ 1 := by
  rw [abs_le] at b ⊢
  constructor
  · rw [le_slide d _ _ a,fixed d.inv a (by norm_num)]; exact b.1
  · rw [slide_le d _ _ a,fixed d.inv a (by norm_num)]; exact b.2

theorem outer (d : Data) (x : ℝ) : slide d (1-1) x=x := by
  simp [slide]

theorem inner (d : Data) {x : ℝ} (a : |x|≤1) : slide d (1- -1) x=d.phi x := by
  have lo := d.phi.monotone (abs_le.mp a).1
  have hi := d.phi.monotone (abs_le.mp a).2
  rw [d.low] at lo
  rw [d.high] at hi
  rw [abs_le] at a
  rw [slide,min_eq_right (by linarith),max_eq_right (by linarith)]

theorem affine (d : Data) :
    Polyhedral (fun u => slide d (1-u.2.2.1) u.2.1) := by
  have s : PL (fun u => (1:ℝ)-u.2.2.1) := (PL.c 1).sub PL.y
  have b := (PL.x.add s).polyhedral.min d.finite
  have a := (PL.x.sub s).polyhedral
  have hi (x y : ℝ) : -min (-x) (-y)=max x y := by grind
  simpa only [slide,neg_one_mul,hi] using ((a.scale (-1)).min (b.scale (-1))).scale (-1)

end
end HardPetal.Annulus
