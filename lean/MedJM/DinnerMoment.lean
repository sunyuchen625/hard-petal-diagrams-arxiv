import DinnerRuns

namespace PetalProbability.Dinner
open Finset Chance
open scoped Classical
noncomputable section
variable {m : ℕ}

variable {k j : ℕ} {S : Finset (H m)}

def arrays (m k : ℕ) := (univ : Finset (H m)).powersetCard k
def moment (m k : ℕ) := mean (m:=m) fun p => ((X p).choose k:ℝ)
def corr (m k : ℕ) := avg (arrays m k) fun S => (1/2:ℝ)^(runs S).card
def mass (m k : ℕ) := N m/(N m-k)*corr m k

theorem array_card (m k : ℕ) : (arrays m k).card=(n m).choose k := by
  rw [arrays,card_powersetCard,card_univ,Fintype.card_fin]

theorem member : S∈arrays m k ↔ S.card=k := by simp [arrays]

theorem occurs (p : P m) (S : Finset (H m)) :
    contains (edges S) p ↔ S ⊆ univ.filter (fun i => (false,i)∈hits p) := by
  constructor
  · intro c i h
    exact mem_filter.mpr ⟨mem_univ _,hit.mpr (c (arc i) (mem_image_of_mem _ h))⟩
  intro g e t
  obtain ⟨i,a,rfl⟩ := mem_image.mp t
  exact hit.mp (mem_filter.mp (g a)).2

theorem moments (m k : ℕ) :
    moment m k = ∑ S ∈ arrays m k, weight (edges S) := by
  have f (p : P m) : ((X p).choose k:ℝ) = ∑ S ∈ arrays m k, bit (contains (edges S) p) := by
    let U := univ.filter (fun i => (false,i)∈hits p)
    have e : (arrays m k).filter (fun S => contains (edges S) p) = U.powersetCard k := by
      ext S
      rw [mem_filter,member,occurs,mem_powersetCard,and_comm]
    have eq : ((U.powersetCard k).card : ℝ)=((X p).choose k:ℝ) := by
      rw [card_powersetCard];rfl
    rw [←eq,←e];simp [bit]
  simp only [moment,mean,f,sums]
  rfl

theorem coeff (h : k<n m) :
    ((M m).descFactorial k:ℝ)*(N m/(N m-k))=
      ((n m).choose k:ℝ)*(k.factorial:ℝ) := by
  have j := Nat.choose_mul_succ_eq (M m) k
  change (M m).choose k * n m = (n m).choose k * (n m-k) at j
  have v : ((M m).choose k:ℝ) * N m = ((n m).choose k:ℝ) * (N m-k) := by
    rw [←size,←Nat.cast_sub h.le]
    exact_mod_cast j
  have u : (k:ℝ)<N m := by rw [←size];exact_mod_cast h
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,←mul_div_assoc,
    div_eq_iff (sub_pos.mpr u).ne',mul_assoc,v]
  ring

theorem mass_formula (h : k<n m) :
    moment m k=Chance.weight 2 k * mass m k := by
  have g : 0<((M m).descFactorial k:ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (by unfold n at h;unfold M;omega)
  have u : 0<(k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  apply mul_left_cancel₀ g.ne'
  rw [moments,mul_sum]
  have t (S : Finset (H m)) (b : S∈arrays m k) :
      ((M m).descFactorial k:ℝ)*weight (edges S)=2^k*(1/2:ℝ)^(runs S).card := by
    have z := member.mp b
    simpa only [z] using exact_probability S (z ▸ h)
  rw [sum_congr rfl t,←mul_sum,←factor, array_card,mass,
    mul_left_comm _ (Chance.weight 2 k),←mul_assoc _ (N m/(N m-k)),coeff h]
  unfold corr Chance.weight
  field_simp

end
end PetalProbability.Dinner
