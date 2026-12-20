import FiniteEstimates
import Mathlib.Analysis.SpecificLimits.Normed

/-! A discrete proof of the estimate for the Poisson equation in S4.
The argument uses the positive Taylor tail instead of an integral. -/
namespace PetalProbability.Stein
open Finset Filter
noncomputable section
variable {z : ℝ}

/-- Relate the particular series used here to Mathlib's real exponential. -/
theorem expo (z : ℝ) : HasSum (fun n : ℕ => z^n/(n.factorial:ℝ)) (Real.exp z) := by
  rw [(Real.summable_pow_div_factorial z).hasSum_iff_tendsto_nat,Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n,hn⟩:=CauSeq.equiv_lim (Complex.cauSeqRe (Complex.exp' z)) ε hε
  refine ⟨n,fun j hj => ?_⟩
  have h:=hn j hj
  rw [Real.dist_eq,Real.exp,Complex.exp,← Complex.lim_re]
  change |Complex.cauSeqRe (Complex.exp' z) j - _| < ε at h
  simp only [Complex.cauSeqRe_apply, Complex.exp',CauSeq.mk_apply,Complex.re_sum,
    Complex.div_natCast_re] at *
  norm_cast at h ⊢

def term (z : ℝ) (k j : ℕ) : ℝ :=
  Real.exp (-z)*z^j*((k-1).factorial:ℝ)/(k+j).factorial

def sol (z : ℝ) (k : ℕ) : ℝ := ∑' j, term z (max k 1) j

def grad (z : ℝ) (k : ℕ) := z*(sol z k-sol z (k+1))

theorem terms (hz : 0<z) (k : ℕ) : Summable (term z k) := by
  have h:= (summable_nat_add_iff k).mpr (Real.summable_pow_div_factorial z)
  refine (h.mul_left (Real.exp (-z)*((k-1).factorial:ℝ)/z^k)).congr ?_
  intro j
  simp only [term,pow_add,Nat.add_comm j k]
  field_simp

theorem sol_pos_index {k : ℕ} (hk : 1≤k) : sol z k=∑' j, term z k j := by
  rw [sol,max_eq_left hk]

theorem first (z : ℝ) : z*sol z 1=1-Real.exp (-z) := by
  have h:=(expo z).tsum_eq
  rw [(Real.summable_pow_div_factorial z).tsum_eq_zero_add] at h
  simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one] at h
  calc
    _ = Real.exp (-z)*(∑' j : ℕ, z^(j+1)/((j+1).factorial:ℝ)) := by
      rw [sol_pos_index le_rfl,← tsum_mul_left,← tsum_mul_left]
      apply tsum_congr
      intro j
      simp only [term,Nat.sub_self,Nat.factorial_zero,Nat.cast_one,pow_succ,Nat.add_comm 1 j]
      ring
    _ = _ := by
      have t:=Real.exp_ne_zero z
      rw [show (∑' j : ℕ, z^(j+1)/((j+1).factorial:ℝ))=Real.exp z-1 by linarith,
          Real.exp_neg]
      field_simp

theorem equation (hz : 0<z) (k : ℕ) :
    z * sol z (k+1) - k * sol z k = (if k=0 then 1 else 0) - Real.exp (-z) := by
  cases k with
  | zero => simp [first z]
  | succ k =>
    have tail : z * sol z (k+2)=((k:ℝ)+1)*∑' j, term z (k+1) (j+1) := by
      rw [sol_pos_index (by omega),← tsum_mul_left,← tsum_mul_left]
      apply tsum_congr
      intro j
      rw [term,term,show k+2+j=k+1+(j+1) by omega,show k+2-1=k+1 by omega,
        Nat.add_sub_cancel,Nat.factorial_succ k,pow_succ]
      push_cast
      ring
    have small : ((k:ℝ)+1)*term z (k+1) 0 = Real.exp (-z) := by
      have d : 0<(k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
      simp only [term,pow_zero,add_zero,Nat.add_sub_cancel,Nat.factorial_succ]
      push_cast
      field_simp
    rw [tail,sol_pos_index (by omega),(terms hz (k+1)).tsum_eq_zero_add]
    simp only [Nat.succ_ne_zero,↓reduceIte,Nat.cast_add,Nat.cast_one]
    linarith

end
end PetalProbability.Stein
#print axioms PetalProbability.Stein.equation
