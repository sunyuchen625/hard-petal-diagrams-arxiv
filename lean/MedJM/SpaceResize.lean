import SpaceLevel

namespace HardPetal.Space
open AmbientTriangle Flat Set Metric Filter Topology Warp CompactSphere
noncomputable section
variable {G : Type} [Group G] {A B S T : Set V} {p q : V} {r R L : ℝ}

variable {x y : ℝ}

def cutAt (r x : ℝ) := min r (max (-r) x)
def resize (r R L x : ℝ) := cutAt r x+((L-r)/(R-r))*(x-cutAt r x)

theorem scale_odd (a : 0≤r) (R L x : ℝ) :
    resize r R L (-x)= -resize r R L x := by
  have e : cutAt r (-x)= -cutAt r x := by unfold cutAt;grind
  unfold resize;rw [e];ring

theorem same (R L : ℝ) (h : |x|≤r) : resize r R L x=x := by
  have t := abs_le.mp h
  rw [resize,cutAt,max_eq_right t.1,min_eq_right t.2,sub_self,mul_zero,add_zero]

theorem larger (a : 0≤r) (R L : ℝ) (h : r≤x) :
    resize r R L x=r+((L-r)/(R-r))*(x-r) := by
  rw [resize,cutAt,max_eq_right (by linarith),min_eq_left h]

structure Resize (r R L : ℝ) : Prop where
  inner : 0≤r
  first : r<R
  last : r<L

theorem Resize.symm (h : Resize r R L) : Resize r L R := ⟨h.inner,h.last,h.first⟩

theorem Resize.positive (h : Resize r R L) : 0<(L-r)/(R-r) :=
  div_pos (sub_pos.mpr h.last) (sub_pos.mpr h.first)

theorem Resize.ends (h : Resize r R L) : resize r R L R=L := by
  rw [larger h.inner _ _ h.first.le,div_mul_cancel₀ _ (sub_pos.mpr h.first).ne',add_sub_cancel]

theorem Resize.recover (h : Resize r R L) (x : ℝ) : resize r L R (resize r R L x)=x := by
  have v (y : ℝ) (e : r≤y) : resize r L R (resize r R L y)=y := by
    have k : r≤resize r R L y := by
      rw [larger h.inner _ _ e]
      exact le_add_of_nonneg_right (mul_nonneg h.positive.le (sub_nonneg.mpr e))
    rw [larger h.inner _ _ k,larger h.inner _ _ e,add_sub_cancel_left]
    have t := (sub_pos.mpr h.first).ne'
    have u := (sub_pos.mpr h.last).ne'
    field_simp
    ring
  rcases le_total |x| r with e|e
  · rw [same _ _ e,same _ _ e]
  rcases (show r≤x ∨ r≤ -x by grind) with j|j
  · exact v x j
  simpa only [scale_odd h.inner,neg_inj] using v (-x) j

theorem Resize.bound (h : Resize r R L) (e : |x|≤R) : |resize r R L x|≤L := by
  have s : resize r R L |x|≤resize r R L R := by
    rcases le_total |x| r with a|a
    · rw [h.ends,same _ _ (by simpa using a : |(|x|)| ≤ r)]
      exact a.trans h.last.le
    rw [larger h.inner _ _ a,larger h.inner _ _ h.first.le]
    gcongr
    exact h.positive.le
  rw [h.ends] at s
  have k : 0≤resize r R L |x| := by
    rcases le_total |x| r with a|a
    · rw [same _ _ (by simpa using a : |(|x|)| ≤ r)];exact abs_nonneg _
    rw [larger h.inner _ _ a]
    exact add_nonneg h.inner (mul_nonneg h.positive.le (sub_nonneg.mpr a))
  rcases le_total 0 x with a|a
  · rw [abs_of_nonneg a] at s k; rwa [abs_of_nonneg k]
  rw [abs_of_nonpos a,scale_odd h.inner] at s k
  rwa [abs_of_nonpos (neg_nonneg.mp k)]

theorem Resize.edge (h : Resize r R L) (e : |x|=R) : |resize r R L x|=L := by
  have a := h.inner.trans h.last.le
  rcases le_total 0 x with m|m
  · rw [abs_of_nonneg m] at e;rw [e,h.ends,abs_of_nonneg a]
  rw [abs_of_nonpos m] at e
  rw [show x= -R by linarith,scale_odd h.inner,h.ends,abs_neg,abs_of_nonneg a]

theorem Resize.max (h : Resize r R L) {y Y : ℝ} (b : y≤R → Y≤L) (e : y=R → Y=L)
    (t : max |x| y=R) : max |resize r R L x| Y=L := by
  rcases max_choice |x| y with u|u
  · exact (max_eq_left ((b (le_max_right _ _ |>.trans_eq t)).trans_eq
      (h.edge (u.symm.trans t)).symm)).trans (h.edge (u.symm.trans t))
  exact (max_eq_right ((h.bound (le_max_left _ _ |>.trans_eq t)).trans_eq
    (e (u.symm.trans t)).symm)).trans (e (u.symm.trans t))

def box (r R L : ℝ) (x : W) :=
  (resize r R L x.1,resize r R L x.2.1,resize r R L x.2.2.1,resize r R L x.2.2.2)

theorem Resize.maps (h : Resize r R L) (x : S3 R) :
    box r R L x.val∈sphere (0:W) L := by
  rw [sphere_iff]
  exact h.max (fun e => max_le (h.bound (max_le_iff.mp e).1)
      (max_le (h.bound (max_le_iff.mp (max_le_iff.mp e).2).1)
        (h.bound (max_le_iff.mp (max_le_iff.mp e).2).2)))
    (fun e => h.max (fun f => max_le (h.bound (max_le_iff.mp f).1) (h.bound (max_le_iff.mp f).2))
      (h.max h.bound h.edge) e) (sphere_iff.mp x.property)

theorem box_pl (r R L : ℝ) : PLMap (box r R L) := by
  have a {f} (k : AmbientTriangle.PL f) : AmbientTriangle.PL (fun x => resize r R L (f x)) := by
    have g : AmbientTriangle.PL (fun x => cutAt r (f x)) :=
      (AmbientTriangle.PL.c r).lo ((AmbientTriangle.PL.c (-r)).hi k)
    exact g.add ((k.sub g).scale _)
  exact ⟨a .time,a .x,a .y,a .z⟩

end
end HardPetal.Space
