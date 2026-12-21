import PolygonalChord

namespace PetalProjection.Rounded
open ReturnGrid Set
noncomputable section


/-- Normalized distance to the boundary of the clipping square. -/
def margin (p : XY) (q : Plane) :=
  max 0 (min (1-8*|q.1-p.1|) (1-8*|q.2-p.2|))

def arg (p : XY) (a d : Dir) (q : Plane) :=
  (8*readAlong p a d q+1)/2

/-- The height on the rounded parametrization differs from that
on the chord. Cut off its correction at the wall of the square. -/
def deltaZ (p : XY) (a d : Dir) (q : Plane) :=
  let s := arg p a d q
  max (-margin p q) (min (margin p q) (W s-s))

theorem deltaZ_cont (p : XY) (a d : Dir) : Continuous (deltaZ p a d) := by
  unfold deltaZ margin arg W U V readAlong
  simp only [Bool.false_eq_true,↓reduceIte]
  fun_prop

theorem vanishes {p : XY} (a d : Dir) {q : Plane} (m : q∉innerOpen p) :
    deltaZ p a d q=0 := by
  change ¬(|q.1-(p.1:ℝ)|<delta ∧ |q.2-(p.2:ℝ)|<delta) at m
  unfold delta at m
  have e : margin p q=0 := by
    unfold margin
    apply max_eq_left
    rcases lt_or_ge |q.1-(p.1:ℝ)| (1/8) with h|h
    · exact min_le_of_right_le (by linarith [le_of_not_gt (fun t => m ⟨h,t⟩)])
    exact min_le_of_left_le (by linarith)
  simp only [deltaZ,e,neg_zero,max_eq_left (min_le_left ..)]

theorem height_error (s : ℝ) (t : s∈Icc (0:ℝ) 1) :
    |W s-s|≤min s (1-s) := by
  have l := t.1
  have r := t.2
  simp only [W,U,V,Bool.false_eq_true,↓reduceIte,abs_le,le_min_iff]
  simp only [min_def,max_def]
  split_ifs <;> constructor <;> first | linarith | constructor <;> linarith

theorem distance_inner (p : XY) (a : Dir) {d : Dir} (h : d≠opposite a)
    (s : ℝ) (t : s∈Icc (0:ℝ) 1) :
    min s (1-s) ≤ margin p (chordToRounding p a d 0 s) := by
  have l := t.1
  have r := t.2
  have f := min_le_left s (1-s)
  have g := min_le_right s (1-s)
  unfold margin
  apply le_max_of_le_right
  change min s (1-s)≤min _ _
  cases a <;> cases d <;> (try exact (h rfl).elim) <;>
    simp only [chordToRounding,lc,vx,vy,delta,zero_mul,one_mul,sub_zero,add_zero] <;>
    apply le_min <;> rw [show ∀ a b : ℝ, a≤1-8*|b| ↔ |b|≤(1-a)/8 from
      fun _ _ => by constructor <;> intro <;> linarith] <;>
    exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem corrected (p : XY) (a : Dir) {d : Dir} (h : d≠opposite a)
    (z Z s : ℝ) (t : s∈Icc (0:ℝ) 1) :
    (1-s)*z+s*Z+(Z-z)*deltaZ p a d (chordToRounding p a d 0 s) = heightAt z Z s := by
  have e : arg p a d (chordToRounding p a d 0 s)=s := by
    rw [arg,chordToRounding_read p h,delta];ring
  have g := abs_le.mp ((height_error s t).trans (distance_inner p a h s t))
  simp only [deltaZ,e,min_eq_right g.2,max_eq_right g.1,heightAt]
  ring

end
end PetalProjection.Rounded
