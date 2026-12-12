import JoinIsotopy
namespace PetalProjection
open ReturnGrid Set
noncomputable section
def pieceA (p : XY) (a b : Dir) (z u : ℝ) := liftPoint (lc p a b (delta*u) 0) z
def pieceB (p : XY) (a b : Dir) (z Z w : ℝ) := liftPoint (lc p a b 0 0) (z+(Z-z)*w)
def pieceC (p : XY) (a b : Dir) (Z v : ℝ) := liftPoint (lc p a b 0 (delta*v)) Z
def germ (p : XY) (a b : Dir) (z Z : ℝ) := pieceA p a b z '' Icc (-1) 0 ∪
   pieceB p a b z Z '' Icc 0 1 ∪ pieceC p a b Z '' Icc 0 1
local macro "evalJoin" : tactic => `(tactic|
  (simp (disch := linarith) [localCurve,pieceA,pieceB,pieceC,lc,liftPoint,U,V,W,heightAt,min_eq_left,min_eq_right,max_eq_left,max_eq_right, *]
   all_goals (repeat' apply And.intro) <;> ring))
private theorem flatLeft (p : XY) (a b : Dir) {z Z s : ℝ} (H : z=Z) (ht : 2*s≤1) :
    localCurve p a b z Z 0 s = pieceA p a b z (2*s-1) := by
  have min0 : min 0 (2*s-1)=2*s-1 := min_eq_right (by linarith)
  have max0 : max 0 (2*s-1)=0 := max_eq_left (by linarith)
  evalJoin
private theorem flatRight (p : XY) (a b : Dir) {z Z s : ℝ} (H : z=Z) (ht : 1≤2*s) :
    localCurve p a b z Z 0 s = pieceC p a b Z (2*s-1) := by
  have min0 : min 0 (2*s-1)=0 := min_eq_left (by linarith)
  have max0 : max 0 (2*s-1)=2*s-1 := max_eq_right (by linarith)
  evalJoin
private theorem riseLeft (p : XY) (a b : Dir) {z Z s : ℝ} (H : z≠Z) (ht : 3*s≤1) :
    localCurve p a b z Z 0 s = pieceA p a b z (3*s-1) := by
  have min0 : min 0 (3*s-1)=3*s-1 := min_eq_right (by linarith)
  have max0 : max 0 (3*s-1)=0 := max_eq_left (by linarith)
  have min1 : min 0 (3*s-2)=3*s-2 := min_eq_right (by linarith)
  have max1 : max 0 (3*s-2)=0 := max_eq_left (by linarith)
  evalJoin
private theorem riseMid (p : XY) (a b : Dir) {z Z s : ℝ} (H : z≠Z) (ht : 1≤3*s ∧ 3*s≤2) :
    localCurve p a b z Z 0 s = pieceB p a b z Z (3*s-1) := by
  obtain ⟨hs,ht⟩ := ht
  have min0 : min 0 (3*s-1)=0 := min_eq_left (by linarith)
  have max0 : max 0 (3*s-1)=3*s-1 := max_eq_right (by linarith)
  have min1 : min 0 (3*s-2)=3*s-2 := min_eq_right (by linarith)
  have max1 : max 0 (3*s-2)=0 := max_eq_left (by linarith)
  evalJoin
private theorem riseRight (p : XY) (a b : Dir) {z Z s : ℝ} (H : z≠Z) (ht : 2≤3*s) :
    localCurve p a b z Z 0 s = pieceC p a b Z (3*s-2) := by
  have min0 : min 0 (3*s-1)=0 := min_eq_left (by linarith)
  have max0 : max 0 (3*s-1)=3*s-1 := max_eq_right (by linarith)
  have min1 : min 0 (3*s-2)=0 := min_eq_left (by linarith)
  have max1 : max 0 (3*s-2)=3*s-2 := max_eq_right (by linarith)
  evalJoin
theorem initialImage (p : XY) (a b : Dir) (z Z : ℝ) :
    localCurve p a b z Z 0 '' Icc 0 1 = germ p a b z Z := by
  ext q
  constructor
  · rintro ⟨s,⟨hs,hu⟩,rfl⟩
    by_cases H : z=Z
    · rcases le_total (2*s) 1 with h|h
      · exact Or.inl (Or.inl ⟨2*s-1,⟨by linarith,by linarith⟩,(flatLeft p a b H h).symm⟩)
      · exact Or.inr ⟨2*s-1,⟨by linarith,by linarith⟩,(flatRight p a b H h).symm⟩
    · rcases le_total (3*s) 1 with h|h
      · exact Or.inl (Or.inl ⟨3*s-1,⟨by linarith,by linarith⟩,(riseLeft p a b H h).symm⟩)
      · rcases le_total (3*s) 2 with h'|h'
        · exact Or.inl (Or.inr ⟨3*s-1,⟨by linarith,by linarith⟩,(riseMid p a b H ⟨h,h'⟩).symm⟩)
        · exact Or.inr ⟨3*s-2,⟨by linarith,by linarith⟩,(riseRight p a b H h').symm⟩
  · rintro ((⟨u,⟨hl,hr⟩,rfl⟩|⟨u,⟨hl,hr⟩,rfl⟩)|⟨u,⟨hl,hr⟩,rfl⟩)
    · by_cases H : z=Z
      · refine ⟨(u+1)/2,⟨by linarith,by linarith⟩,?_⟩
        rw [flatLeft p a b H (by linarith)]; congr 1; ring
      · refine ⟨(u+1)/3,⟨by linarith,by linarith⟩,?_⟩
        rw [riseLeft p a b H (by linarith)]; congr 1; ring
    · by_cases H : z=Z
      · refine ⟨1/2,by norm_num [mem_Icc],?_⟩
        rw [flatLeft p a b H (by norm_num)]; simp [pieceA,pieceB,H]
      · refine ⟨(u+1)/3,⟨by linarith,by linarith⟩,?_⟩
        rw [riseMid p a b H ⟨by linarith,by linarith⟩]; congr 1; ring
    · by_cases H : z=Z
      · refine ⟨(u+1)/2,⟨by linarith,by linarith⟩,?_⟩
        rw [flatRight p a b H (by linarith)]; congr 1; ring
      · refine ⟨(u+2)/3,⟨by linarith,by linarith⟩,?_⟩
        rw [riseRight p a b H (by linarith)]; congr 1; ring
end
end PetalProjection
