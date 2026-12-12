import RoundedJoin
namespace PetalProjection
open ReturnGrid Set
noncomputable section
def U (flat : Bool) (s : ℝ) := min 0 ((if flat then 2 else 3)*s-1)
def V (flat : Bool) (s : ℝ) := max 0 (if flat then 2*s-1 else 3*s-2)
def W (s : ℝ) := 3*s-1-U false s-V false s
def heightAt (z Z s : ℝ) := z+(Z-z)*W s
def liftPoint (q : Plane) (z : ℝ) : Space := (q.1,q.2,z)
def localCurve (p : XY) (a b : Dir) (z Z t s : ℝ) : Space :=
  let f := decide (z=Z)
  liftPoint (lc p a b ((1-t)*delta*U f s+t*leftC s) ((1-t)*delta*V f s+t*rightC s)) (heightAt z Z s)
def planeOf (x : Space) : Plane := (x.1,x.2.1)
theorem localContinuous (p : XY) (a b : Dir) (z Z : ℝ) :
    Continuous (fun q : ℝ×ℝ => localCurve p a b z Z q.1 q.2) := by
  by_cases H : z=Z <;> simp [localCurve,U,V,W,lc,liftPoint,heightAt,leftC,rightC,H] <;> exact ⟨by fun_prop,by fun_prop,by fun_prop⟩
theorem localEnds (p : XY) (a b : Dir) (z Z t : ℝ) :
    localCurve p a b z Z t 0=liftPoint (lc p a b (-delta) 0) z ∧
    localCurve p a b z Z t 1=liftPoint (lc p a b 0 delta) Z := by
  by_cases H : z=Z <;> norm_num [localCurve,U,V,W,heightAt,leftC,rightC,H] <;>
    constructor <;> congr 2 <;> ring
theorem localFinal (p : XY) (a b : Dir) (z Z s : ℝ) :
    planeOf (localCurve p a b z Z 1 s) = rounding p a b s := by
  simp [localCurve,planeOf,liftPoint,rounding]
theorem localRead (p : XY) {a b : Dir} (h : b≠opposite a) (z Z t s : ℝ) :
    readAlong p a b (planeOf (localCurve p a b z Z t s)) =
      (1-t)*delta*(U (decide (z=Z)) s+V (decide (z=Z)) s)+t*delta*(2*s-1) := by
  change readAlong p a b (lc p a b _ _) = _
  rw [read_lc p h]; unfold leftC rightC; ring
private theorem uvMono (f : Bool) {s r : ℝ} (h : s≤r) : U f s+V f s ≤ U f r+V f r := by
  apply add_le_add
  · apply min_le_min_left; cases f <;> dsimp <;> linarith
  · apply max_le_max_left; cases f <;> dsimp <;> linarith
theorem localProjectedInj (p : XY) {a b : Dir} (h : b≠opposite a) (z Z : ℝ) {t : ℝ}
    (ht : 0<t) (ht' : t≤1) : Function.Injective (fun s => planeOf (localCurve p a b z Z t s)) := by
  have mono : StrictMono (fun s => readAlong p a b (planeOf (localCurve p a b z Z t s))) := by
    intro x y hxy
    simp only [localRead p h]
    have G := mul_le_mul_of_nonneg_left (uvMono (decide (z=Z)) hxy.le) (show 0≤(1-t)*delta by unfold delta; have := sub_nonneg.mpr ht'; positivity)
    have T := mul_lt_mul_of_pos_left (show 2*x-1<2*y-1 by linarith) (show 0<t*delta by unfold delta; positivity)
    linarith
  exact fun _ _ e => mono.injective (congrArg (readAlong p a b) e)
theorem localEmbedded (p : XY) {a b : Dir} (h : b≠opposite a) (z Z : ℝ) {t : ℝ}
    (ht : t∈Icc (0:ℝ) 1) : Function.Injective (localCurve p a b z Z t) := by
  rcases ht.1.eq_or_lt with ht0|ht0
  · subst t
    intro s r e
    have projEq := congrArg (fun q => readAlong p a b (planeOf q)) e
    simp only [localRead p h,sub_zero,one_mul,zero_mul,add_zero] at projEq
    have zEq := congrArg (fun q : Space => q.2.2) e
    change heightAt z Z s=heightAt z Z r at zEq
    by_cases H : z=Z
    · have F (x : ℝ) : U true x+V true x=2*x-1 := by
        simp only [U,V,↓reduceIte]
        rcases le_total (2*x-1) 0 with a|a
        · rw [min_eq_right a,max_eq_left a]; ring
        · rw [min_eq_left a,max_eq_right a]; ring
      simp only [H,decide_true,F,delta] at projEq
      linarith
    · have hw : W s=W r := mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm H))
          (show (Z-z)*W s=(Z-z)*W r by simpa [heightAt] using zEq)
      simp only [H,decide_false] at projEq
      unfold W at hw; unfold delta at projEq; linarith
  · exact fun _ _ e => localProjectedInj p h z Z ht0 ht.2 (congrArg planeOf e)
end
end PetalProjection
