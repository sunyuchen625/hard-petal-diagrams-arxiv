import WarpMove

namespace HardPetal.Warp
open AmbientTriangle Vertical Set
noncomputable section

/-! Localizing a space-time PL map. Expand a scalar into min and
max of functions affine in time. A sufficiently steep line can be
intersected with every piece, with the answer again PL. -/
namespace Cutoff
abbrev Scalar := W → ℝ

inductive Tree : Scalar → Prop where
  | leaf (a : ℝ) {g : Scalar} (p : PL g) :
      Tree (fun x => a*x.1+g (0,x.2))
  | lo {f g} : Tree f → Tree g → Tree (fun x => min (f x) (g x))
  | hi {f g} : Tree f → Tree g → Tree (fun x => max (f x) (g x))

variable {f g : Scalar}

theorem Tree.shift (s : Tree f) (a : ℝ) (p : PL g) :
    Tree (fun x => a*x.1+g (0,x.2)+f x) := by
  induction s with
  | @leaf b h t =>
    have e : (fun x : W => a*x.1+g (0,x.2)+(b*x.1+h (0,x.2)))=
        (fun x : W => (a+b)*x.1+(g (0,x.2)+h (0,x.2))) := by funext;ring
    rw [e]
    exact .leaf _ (p.add t)
  | lo _ _ l r => simp only [←min_add_add_left]; exact .lo l r
  | hi _ _ l r => simp only [←max_add_add_left]; exact .hi l r

theorem Tree.add (s : Tree f) (t : Tree g) : Tree (fun x => f x+g x) := by
  induction s with
  | leaf a p => exact t.shift a p
  | lo _ _ l r => simp only [←min_add_add_right]; exact .lo l r
  | hi _ _ l r => simp only [←max_add_add_right]; exact .hi l r

theorem Tree.mul (s : Tree f) (a : ℝ) : Tree (fun x => a*f x) := by
  induction s with
  | @leaf b h t =>
    simp only [mul_add,←mul_assoc]
    exact .leaf _ (t.scale a)
  | @lo x y _ _ l r =>
    rcases le_total 0 a with p|p
    · have u : ∀ b c : ℝ, a*min b c=min (a*b) (a*c) := by
        intro b c;rcases le_total b c with e|e
        · rw [min_eq_left e,min_eq_left (mul_le_mul_of_nonneg_left e p)]
        · rw [min_eq_right e,min_eq_right (mul_le_mul_of_nonneg_left e p)]
      simp only [u];exact .lo l r
    · have u : ∀ b c : ℝ, a*min b c=max (a*b) (a*c) := by
        intro b c;rcases le_total b c with e|e
        · rw [min_eq_left e,max_eq_left (mul_le_mul_of_nonpos_left e p)]
        · rw [min_eq_right e,max_eq_right (mul_le_mul_of_nonpos_left e p)]
      simp only [u];exact .hi l r
  | @hi x y _ _ l r =>
    rcases le_total 0 a with p|p
    · have u : ∀ b c : ℝ, a*max b c=max (a*b) (a*c) := by
        intro b c;rcases le_total b c with e|e
        · rw [max_eq_right e,max_eq_right (mul_le_mul_of_nonneg_left e p)]
        · rw [max_eq_left e,max_eq_left (mul_le_mul_of_nonneg_left e p)]
      simp only [u];exact .hi l r
    · have u : ∀ b c : ℝ, a*max b c=min (a*b) (a*c) := by
        intro b c;rcases le_total b c with e|e
        · rw [max_eq_right e,min_eq_right (mul_le_mul_of_nonpos_left e p)]
        · rw [max_eq_left e,min_eq_left (mul_le_mul_of_nonpos_left e p)]
      simp only [u];exact .lo l r

theorem expand (p : PL f) : Tree f := by
  induction p with
  | c a => simpa using Tree.leaf 0 (PL.c a)
  | time => simpa using Tree.leaf 1 (PL.c 0)
  | x => simpa using Tree.leaf 0 PL.x
  | y => simpa using Tree.leaf 0 PL.y
  | z => simpa using Tree.leaf 0 PL.z
  | add _ _ a b => exact a.add b
  | scale c _ a => exact a.mul c
  | lo _ _ a b => exact .lo a b
  | hi _ _ a b => exact .hi a b
end Cutoff

end
end HardPetal.Warp
