import CapFrame

namespace HardPetal.Petal.Fill
open AmbientTriangle Vertical Warp Set Board
noncomputable section
variable {n i j k : ℕ} {t r : ℝ} {y : Labels} {A B C : V} {F U D E : Set V}

/-- Central heights and the two independently chosen heights on
each cutting chord. -/
structure Paint where
  h : Labels
  l : Labels
  r : Labels

def plain (y : Labels) : Paint := ⟨y,y,fun i => y (i+1)⟩

/-- Slope order of the lines through the crossing. Index 2n+1
refers to the continuation of strand zero. -/
structure Pencil (n : ℕ) (d : Labels) : Prop where
  down : ∀ i j, i<j → j≤2*n → d j<d i
  seam : d (2*n+1)=d 0

def Sorted (n : ℕ) (y h : Labels) :=
  ∀ i≤2*n+1, ∀ j≤2*n+1, h i≤h j ↔ y i≤y j

theorem pencil (n : ℕ) : Pencil n (slope n) := by
  refine ⟨fun i j a b => ?_,by simp [slope]⟩
  rw [slope_at (by omega),slope_at (by omega)]
  exact sub_lt_sub_left (by exact_mod_cast a) _

def L (n : ℕ) (d : Labels) (f : Paint) (i : ℕ) : V :=
  ((fan n).a i, f.l i, ((fan n).a i-n)*d i)

def R (n : ℕ) (d : Labels) (f : Paint) (i : ℕ) : V :=
  ((fan n).b i, f.r i, ((fan n).b i-n)*d (i+1))

def spoke (n : ℕ) (d : Labels) (f : Paint) (i : ℕ) :=
  arc (apex n (f.h i)) (L n d f i) ∪ arc (apex n (f.h (i+1))) (R n d f i)

def beam (n : ℕ) (d : Labels) (f : Paint) (i : ℕ) := arc (L n d f i) (R n d f i)

def spokeSet (n : ℕ) (d : Labels) (f : Paint) :=
  ⋃ i∈slots (2*n+1), spoke n d f i

def sketch (n : ℕ) (d : Labels) (f : Paint) :=
  spokeSet n d f ∪ ⋃ i∈slots (2*n+1), beam n d f i

theorem spoke_poly (n : ℕ) (d : Labels) (f : Paint) : Poly (spokeSet n d f) :=
  .finite (finite_Iio _) fun _ _ => .join (.line ..) (.line ..)

theorem sketch_poly (n : ℕ) (d : Labels) (f : Paint) : Poly (sketch n d f) :=
  (spoke_poly n d f).join (.finite (finite_Iio _) fun _ _ => .line ..)

theorem canonical (n : ℕ) (y : Labels) : sketch n (slope n) (plain y)=display n y := by
  have eq (i : ℕ) : petal n y i=spoke n (slope n) (plain y) i ∪ beam n (slope n) (plain y) i :=
    union_right_comm ..
  ext x
  simp only [sketch,spokeSet,display,mem_union,mem_iUnion,eq]
  grind

end
end HardPetal.Petal.Fill
