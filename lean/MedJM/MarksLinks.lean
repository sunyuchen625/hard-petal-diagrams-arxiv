import MarksContraction

namespace PetalProbability.Marks
open Finset Chance Local
open scoped Classical
noncomputable section
variable {m : ℕ} {S T D : Finset (H m)} {s : Panel m} {p q : P m}
variable {x y z i j a b u v : H m}

variable {k : ℕ}

theorem desc (h : 20≤m) (a : k≤10) :
    (N m/2)^k ≤ ((Dinner.M m).descFactorial k:ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub (by unfold Dinner.M;omega),
      Dinner.msize]
    have t := pos m
    have u : (k:ℝ)≤9 := by exact_mod_cast (show k≤9 by omega)
    exact mul_le_mul (by linarith [big (show 10≤m by omega)]) (ih (by omega))
      (by positivity) (by linarith [big (show 10≤m by omega)])

def scale (m k : ℕ) := (4/N m)^k
theorem scale_pos (m k : ℕ) : 0<scale m k := by have := pos m;unfold scale;positivity

theorem cost (h : 20≤m) {G : Dinner.Graph m} (g : Dinner.simple G) (a : G.card≤10) :
    Dinner.weight G≤scale m G.card := by
  have t := pos m
  have u := contraction g (by unfold Dinner.n;omega)
  have b := mul_le_mul_of_nonneg_right (desc h a) (show 0≤Dinner.weight G from prob_nn _)
  apply le_of_mul_le_mul_left _ (by positivity : 0<(N m/2)^G.card)
  rw [scale,←mul_pow,show N m/2*(4/N m)=2 by field_simp;ring]
  exact b.trans u

/-- Short arcs are identified by starting height and forward length. -/
abbrev Link (m : ℕ) := H m × ℕ
abbrev Pattern (m : ℕ) := Finset (Link m)
def link (e : Link m) : Dinner.Edge m := (e.1,e.1▹e.2)
def short (e : Link m) := 1≤e.2 ∧ e.2≤20
def valid (T : Pattern m) := ∀ e∈T, short e
def has (p : P m) (e : Link m) := adj e.1 (e.1▹e.2) p
def realize (T : Pattern m) (p : P m) := ∀ e∈T, has p e

variable {G : Pattern m}

theorem simple (h : 20≤m) (g : valid G) : Dinner.simple (G.image link) := by
  intro e k
  obtain ⟨⟨x,i⟩,a,rfl⟩ := mem_image.mp k
  obtain ⟨b,c⟩ := g _ a
  change 1≤ i at b
  change i≤20 at c
  constructor
  · change x≠x▹i
    simpa only [at0] using neq h x (show 0≤40 by decide) (show i≤40 by omega) (by omega)
  intro t
  obtain ⟨⟨y,j⟩,w,e⟩ := mem_image.mp t
  obtain ⟨l,r⟩ := g _ w
  change 1≤ j at l
  change j≤20 at r
  obtain ⟨rfl,z⟩ := Prod.mk.inj (show (y,y▹j)=(x▹i,x) from e)
  rw [span] at z
  exact neq h x (show i+j≤40 by omega) (show 0≤40 by decide) (by omega) (z.trans (at0 _).symm)

theorem transport_count (h : 20≤m) (g : valid G) : (G.image link).card=G.card := by
  apply card_image_of_injOn
  rintro ⟨x,i⟩ a ⟨y,j⟩ b k
  obtain ⟨rfl,w⟩ := Prod.mk.inj (show (x,x▹i)=(y,y▹j) from k)
  have u : i≤20 := (g _ a).2
  have v : j≤20 := (g _ b).2
  exact Prod.ext rfl ((at_eq h _ (by change i≤40;omega) (by change j≤40;omega)).mp w)

theorem costs (h : 20≤m) (g : valid G) (a : G.card≤10) {A : P m → Prop}
    (e : ∀ p, A p → realize G p) : Pr A≤scale m G.card := by
  have w := transport_count h g
  have v := cost h (simple h g) (by omega)
  rw [w] at v
  refine le_trans (mono ?_) v
  intro p _
  apply bit_le
  intro l z y
  obtain ⟨i,u,rfl⟩ := mem_image.mp y
  exact e _ l i u

end
end PetalProbability.Marks
