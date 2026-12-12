import JoinIsotopy
import EdgePorts
namespace PetalProjection
open ReturnGrid Set
noncomputable section
def innerOpen (p : XY) : Set Plane := {q | |q.1-(p.1:ℝ)|<delta ∧ |q.2-(p.2:ℝ)|<delta}
private theorem offsets {u v : ℝ} (hu : u≤0) (hv : 0≤v) (p : XY) (a b : Dir) :
    |(lc p a b u v).1-(p.1:ℝ)|≤ -u+v ∧ |(lc p a b u v).2-(p.2:ℝ)|≤ -u+v := by
  cases a <;> cases b <;> simp only [lc,vx,vy,abs_le] <;> (repeat' apply And.intro) <;> linarith
private theorem initialNorm (f : Bool) {s : ℝ} (hs : 0<s) (he : s<1) :
    U f s≤0 ∧ 0≤V f s ∧ -U f s+V f s<1 := by
  cases f <;> simp [U,V,min_def,max_def] <;> split_ifs <;> (repeat' apply And.intro) <;> linarith
theorem insideThroughout (p : XY) (a b : Dir) (z Z : ℝ) {t s : ℝ} (ht : t∈Icc (0:ℝ) 1)
    (hs : s∈Ioo (0:ℝ) 1) : planeOf (localCurve p a b z Z t s)∈innerOpen p := by
  let f := decide (z=Z)
  obtain ⟨A,B,C⟩ := initialNorm f hs.1 hs.2
  have d : 0<delta := by norm_num [delta]
  have t₀:=ht.1; have t₁:=ht.2
  have T : 0≤1-t := sub_nonneg.mpr t₁
  have L : leftC s≤0 := by unfold leftC; exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  have R : 0≤rightC s := by unfold rightC; positivity
  have D : -leftC s+rightC s<delta := by
    have ss := mul_pos hs.1 (sub_pos.mpr hs.2)
    unfold leftC rightC delta
    nlinarith
  have E : -delta*U f s+delta*V f s<delta := by nlinarith [mul_pos d (sub_pos.mpr C)]
  let u := (1-t)*delta*U f s+t*leftC s
  let v := (1-t)*delta*V f s+t*rightC s
  have u₀ : u≤0 := add_nonpos (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg T d.le) A) (mul_nonpos_of_nonneg_of_nonpos t₀ L)
  have v₀ : 0≤v := add_nonneg (mul_nonneg (mul_nonneg T d.le) B) (mul_nonneg t₀ R)
  have ub : -u+v<delta := by
    change -((1-t)*delta*U f s+t*leftC s)+((1-t)*delta*V f s+t*rightC s)<delta
    rcases eq_or_lt_of_le t₀ with eq|ne
    · subst t; simpa using E
    · nlinarith only [mul_nonneg T (sub_nonneg.mpr E.le),mul_pos ne (sub_pos.mpr D)]
  exact ⟨lt_of_le_of_lt (offsets u₀ v₀ p a b).1 ub,lt_of_le_of_lt (offsets u₀ v₀ p a b).2 ub⟩
end
end PetalProjection
