import PatchTrack

namespace HardPetal.Motion
open AmbientTriangle AmbientTriangle.Disk Fill Atlas
noncomputable section

variable {S : Type*} [TopologicalSpace S]

/-- A single motion on the central slab and on both collars. The
parameter condition identifies all restrictions at the seams. -/
structure Track (h : S ≃ₜ S) where
  act : ℝ → ℝ → S ≃ S
  cont : Continuous fun v : Param × S => act v.1.1.val v.1.2.val v.2
  back : Continuous fun v : Param × S => (act v.1.1.val v.1.2.val).symm v.2
  start : ∀ z x, act 0 z x=x
  finish : ∀ z, |z|≤1 → ∀ x, act 1 z x=h x
  outside : ∀ t z, 2≤|z| → ∀ x, act t z x=x
  same : ∀ t z t' z', rho t z = rho t' z' → ∀ x, act t z x=act t' z' x

variable {h g : S ≃ₜ S} {c : Placement S} {u : Patch c}

def motion [T2Space S] (f : Fixed u h) (r : Regular c h) : Track h where
  act t z := ⟨step f r t z,step f.symm r.symm t z,undo f r t z,undo f.symm r.symm t z⟩
  cont := stepCont f r
  back := stepCont f.symm r.symm
  start := atStart f r le_rfl
  finish _ := atEnd f r
  outside t _ a := atRest f r a t
  same _ _ _ _ := equalParam f r

def Track.thenDo (a : Track h) (b : Track g) : Track (h.trans g) where
  act t z := (a.act t z).trans (b.act t z)
  cont := b.cont.comp (continuous_fst.prodMk a.cont)
  back := a.back.comp (continuous_fst.prodMk b.back)
  start z x := by simp only [Equiv.trans_apply,a.start,b.start]
  finish z m x := by simp only [Equiv.trans_apply,a.finish z m,b.finish z m,Homeomorph.trans_apply]
  outside t z m x := by simp only [Equiv.trans_apply,a.outside t z m,b.outside t z m]
  same t z t' z' e x := by
    simp only [Equiv.trans_apply,a.same _ _ _ _ e,b.same _ _ _ _ e]

theorem middle (a : Track h) {t z : ℝ} (ht : t≤1) (hz : |z|≤1) :
    a.act t z = a.act t 0 := by
  apply Equiv.ext
  exact a.same _ _ _ _ ((core ht hz).trans (core ht (by norm_num : |(0:ℝ)|≤1)).symm)

theorem collarEq (a : Track h) {s t z : ℝ} (hz : |z|=1+s) (hs : s≤1) :
    a.act t z = a.act (min t (1-s)) 0 := by
  have e : 0≤s+1 := by linarith [abs_nonneg z]
  apply Equiv.ext
  apply a.same
  rw [collar hz hs,rho,depth]
  simp only [abs_zero,sub_zero,max_eq_right (by norm_num : (0:ℝ)≤2)]
  rw [min_eq_left ((min_le_right _ _).trans (by linarith : 1-s≤2))]

theorem collarStart (a : Track h) {z t : ℝ} (hz : |z|=1) (ht : t≤1) :
    a.act t z = a.act t 0 := middle a ht hz.le

theorem collarEnd (a : Track h) {s z : ℝ} (hz : |z|=1+s) (lo : 0≤s) (hi : s≤1) :
    a.act 1 z = a.act (1-s) 0 := by
  rw [collarEq a hz hi,min_eq_right (sub_le_self _ lo)]

theorem onSeam (a : Track h) {t s z : ℝ} (hz : |z|=1+s) (hs : s≤1) (e : t+s=1) :
    a.act t z=a.act t 0 ∧ a.act t z=a.act (1-s) 0 := by
  rw [collarEq a hz hs,show 1-s=t by linarith,min_self]
  exact ⟨rfl,rfl⟩

end
end HardPetal.Motion
#print axioms HardPetal.Motion.Track.thenDo
#print axioms HardPetal.Motion.collarEq
