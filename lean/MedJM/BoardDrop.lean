import BoardWindow

namespace HardPetal.Board
open AmbientTriangle Vertical Warp Set
noncomputable section

variable {A : Set V} {u v a b m n x i j z : ℝ}
theorem Window.drop (w : Window A u v a b m n) (p : x≠u) (q : x≠v)
    (e : ∀ y z, (x,y,z)∉A) :
    Iso (A∪joint u v a b m n x) ((A∪joints u v a b m n)∪middle u v m n) := by
  let B := A∪arch u v m n x
  have pl : Poly B := .join w.poly (poly_arch ..)
  have h : Iso ((B∪cap v b n)∪cap u a m) ((B∪cap v b n)∪tent u a m) := by
    apply bend _ _ _ (pl.join (poly_top ..))
    rintro y z ((t|t)|t)
    · exact w.stripe _ _ _ t (span.left ..)
    · exact arch_base p.symm t
    exact (w.lt.ne (top_at zero_le_one t).1).elim
  have k : Iso ((B∪tent u a m)∪cap v b n) ((B∪tent u a m)∪tent v b n) := by
    apply bend _ _ _ (pl.join (poly_tent ..))
    rintro y z ((t|t)|t)
    · exact w.stripe _ _ _ t (span.right ..)
    · exact arch_base q.symm t
    exact (w.lt.ne' (tent_data t).1).elim
  have r := w.room p q e
  have g : Iso (A∪joint u v a b m n x) ((A∪joints u v a b m n)∪arch u v m n x) := by
    rw [union_right_comm B (cap v b n) (tent u a m)] at h
    have f := h.trans k
    unfold B at f
    unfold joint joints
    convert f using 1 <;> ac_rfl
  exact g.trans (r.route.trans (travel w.pair r.poly r.base))

def rise (i a m x y z w : ℝ) :=
  x=i ∧ ∃ t, (0:ℝ)≤t ∧ t≤3 ∧ y=atStep a m t ∧ z=peak t ∧ w=t/3

def deck (u v m n x y z w : ℝ) :=
  ∃ t, (0:ℝ)≤t ∧ t≤3 ∧ x=atStep u v t ∧ y=crossAt m n t ∧ z=trench t ∧ w=1

def liftUp (u v a b m n x y z w : ℝ) :=
  rise u a m x y z w ∨ rise v b n x y z w ∨ deck u v m n x y z w

variable {y t r s : ℝ}
theorem rise.unique (e : a≠m) (h : rise u a m x y z t)
    (k : rise u a m x y r s) : z=r ∧ t=s := by
  obtain ⟨_,i,_,_,g,rfl,rfl⟩ := h
  obtain ⟨_,j,_,_,f,rfl,rfl⟩ := k
  rw [uniq_step e (g.symm.trans f)];exact ⟨rfl,rfl⟩

theorem rise.tip (e : a≠m) (h : rise u a m x m z t) : z=0 ∧ t=1 := by
  obtain ⟨_,i,_,_,g,rfl,rfl⟩ := h
  rw [uniq_step e (g.symm.trans (step_end ..).symm)]
  norm_num [peak]

theorem rise.order (h : rise u a m x y z t) (e : y≠m) :
    0≤z ∧ 0≤t ∧ (0=z ↔ 0=t) := by
  obtain ⟨_,i,l,k,rfl,rfl,rfl⟩ := h
  have z : i≠3 := by rintro rfl;exact e (step_end ..)
  refine ⟨(peak_bounds l k).1,by linarith,?_⟩
  unfold peak;grind

end
end HardPetal.Board
