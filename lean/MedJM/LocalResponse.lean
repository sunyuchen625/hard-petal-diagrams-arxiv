import LocalUnion

namespace PetalProbability.Local
open Finset Chance
open scoped Classical
noncomputable section
variable {m : ℕ} {S T D : Finset (H m)} {s : Panel m} {p q : P m}
variable {x y z i j : H m}

def active (D : Finset (H m)) := univ.filter (loose D)
def fixed (D : Finset (H m)) := univ.filter fun i => ¬loose D i
def block (D : Finset (H m)) (p : P m) := count (fixed D) (fun i => edge i p)
def collision (D : Finset (H m)) (p : P m) := pairs (fixed D) (fun i => edge i p)
def freeScore (D : Finset (H m)) (p : P m) :=
  bit (safe D p)+c*count (active D) (fun i => edge i p)
def farScore (T : Finset (H m)) (p : P m) :=
  bit (off T p)+c*count (touch T)ᶜ (fun i => edge i p)
def score (p : P m) := bit (clear p)+c*w p

theorem decompose (a : D⊆T) (p : P m) :
    count (active D) (fun i => edge i p)=count (zone D T) (fun i => edge i p)+
      count (touch T)ᶜ (fun i => edge i p) := by
  have e : zone D T ∪ (touch T)ᶜ=active D := by
    ext i
    have z : i∉touch T → loose D i := fun l => .inl fun k => l (within.mpr (.inl (a k)))
    by_cases y : i∈touch T
    · simp [zone,active,y]
    simp [zone,active,y,z y]
  rw [←e,count,sum_union,count,count]
  exact disjoint_left.mpr fun _ h k => mem_compl.mp k (in_zone.mp h).1

theorem base_error (h : 20≤m) (d : D.card≤15) (l : T.card≤17) (a : D⊆T)
    (f : Free s D) (w : ∀ p∈s, NoHole D p) :
    |avg s (freeScore D)-avg s (farScore T)| ≤ 840000/(N m)^2 := by
  have v := pos m
  have k : ((zone D T).card:ℝ)≤51 := by
    exact_mod_cast (card_filter_le (touch T) (loose D)).trans ((bound T).trans (by omega : 3*T.card≤51))
  have e (p) (_ : p∈s) (t : off T p) : ¬safe D p ↔ ∃ i∈zone D T, edge i p :=
    ⟨patch a t,fun ⟨i,u,y⟩ r => r i (in_zone.mp u).2 y⟩
  have b := bonferroni (F:=fun p i => edge i p) (fun _ _ => safe_off a) e
  have y := second (u:=s) (t:=zone D T) (F:=fun p i => edge i p)
    (v:=16/(N m)^2) (by positivity)
    (fun _ t _ r g => double h d f w g (in_zone.mp t).2 (in_zone.mp r).2)
  have z := b.trans (y.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) k 2) (by positivity)))
  have o : |(∑ i ∈ zone D T, avg s (fun p => bit (edge i p)*bit (off T p)))-
      c*avg s (fun p => count (zone D T) (fun i => edge i p))|≤51*(15600/(N m)^2) := by
    unfold count
    rw [sums,mul_sum,←sum_sub_distrib]
    refine (abs_sum_le_sum_abs ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_right k (by positivity)))
    rw [←nsmul_eq_mul,←sum_const]
    exact sum_le_sum (fun _ r => localize h d l a f r)
  unfold freeScore farScore
  simp only [decompose a,Chance.add,mul]
  rw [abs_le] at z o ⊢
  simp only [div_eq_mul_inv] at z o ⊢
  constructor <;> linarith [show 0<(N m ^ 2)⁻¹ by positivity]

end
end PetalProbability.Local
