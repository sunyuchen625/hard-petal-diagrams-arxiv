import AffineProduct
import Mathlib.Algebra.Field.ZMod

namespace HardPetal.AffineTest
open Angular Flat Zone
noncomputable section
variable {n i j k b d e p : ℕ} {w : Word} {G H : Type} [Group G] [CommGroup H] {a : ℕ → G}

variable {R : Type} [Field R]

@[ext] structure Aff (R : Type) [Field R] where
  slope : Rˣ
  offset : R

instance : Group (Aff R) where
  mul g h := ⟨g.slope*h.slope, (g.slope:R)*h.offset+g.offset⟩
  one := ⟨1,0⟩
  inv g := ⟨g.slope⁻¹,-(g.slope⁻¹:Rˣ).val*g.offset⟩
  mul_assoc x y z := by
    change Aff.mk ((x.slope*y.slope)*z.slope) ((↑(x.slope*y.slope):R)*z.offset+((x.slope:R)*y.offset+x.offset))=
      Aff.mk (x.slope*(y.slope*z.slope)) ((x.slope:R)*((y.slope:R)*z.offset+y.offset)+x.offset)
    simp [mul_assoc,mul_add,add_assoc]
  one_mul x := by
    change Aff.mk (1*x.slope) ((↑(1:Rˣ))*x.offset+0)=x
    simp
  mul_one x := by
    change Aff.mk (x.slope*1) ((x.slope:R)*0+x.offset)=x
    simp
  inv_mul_cancel x := by
    change Aff.mk (x.slope⁻¹*x.slope) (_+ -_ * _)=Aff.mk 1 0
    simp

def slope : Aff R →* Rˣ where
  toFun := Aff.slope
  map_mul' _ _ := rfl
  map_one' := rfl

def act (g : Aff R) : Equiv.Perm R where
  toFun x := (g.slope:R)*x+g.offset
  invFun x := (g.slope⁻¹:Rˣ).val*(x-g.offset)
  left_inv x := by dsimp only;rw [add_sub_cancel_right,←mul_assoc,Units.inv_mul,one_mul]
  right_inv x := by dsimp only;rw [←mul_assoc,Units.mul_inv,one_mul,sub_add_cancel]

def affine (R : Type) [Field R] : Action (Aff R) R where
  toFun := act
  map_one' := by
    apply Equiv.ext;intro x
    change (↑(1:Rˣ):R)*x+0=x
    simp
  map_mul' g h := by
    apply Equiv.ext;intro x
    change (↑(g.slope*h.slope):R)*x+((g.slope:R)*h.offset+g.offset)=
      (g.slope:R)*((h.slope:R)*x+h.offset)+g.offset
    simp [add_assoc,mul_add,mul_assoc]

def rotate (R : Type) [Field R] (d : ℕ) : Action (Aff R) Rˣ where
  toFun g := Equiv.mulLeft (g.slope^d)
  map_one' := by
    apply Equiv.ext;intro x
    change (1:Rˣ)^d*x=x
    simp
  map_mul' g h := by
    apply Equiv.ext;intro x
    change (g.slope*h.slope)^d*x=g.slope^d*(h.slope^d*x)
    rw [mul_pow,mul_assoc]

def test (R : Type) [Field R] (d e : ℕ) : Test (Aff R) :=
  fun t => t _ (rotate R d) ∧ ¬t _ (rotate R e) ∧ ¬t _ (affine R)

end
end HardPetal.AffineTest
