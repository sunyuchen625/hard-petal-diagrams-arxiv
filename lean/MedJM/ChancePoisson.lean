import ChanceGenerator

namespace PetalProbability.Chance
open Finset
open scoped Classical
noncomputable section
variable {m : ℕ}

def unit (f : ℕ → ℝ) := ∀ i, 0 ≤ f i ∧ f i ≤ 1
def weight (z : ℝ) (k : ℕ) := z^k / (k.factorial:ℝ)
def expect (z : ℝ) (f : ℕ → ℝ) := Real.exp (-z)*∑' k, weight z k*f k

variable {z : ℝ} {f : ℕ → ℝ}

theorem distribution (z : ℝ) : HasSum (weight z) (Real.exp z) := Stein.expo _

theorem summable (hz : 0<z) (u : unit f) :
    Summable (fun k => weight z k*f k) := by
  apply Summable.of_norm_bounded (distribution z).summable
  intro k
  have t : 0≤weight z k := by unfold weight;positivity
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg t (u k).1)]
  exact mul_le_of_le_one_right t (u k).2

theorem bounded (hz : 0<z) (u : unit f) : 0≤expect z f ∧ expect z f≤1 := by
  have t (i) : 0≤weight z i := by unfold weight;positivity
  unfold expect
  constructor
  · exact mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun i => mul_nonneg (t i) (u i).1)
  have g := (summable hz u).tsum_le_tsum (fun i => mul_le_of_le_one_right (t i) (u i).2)
    (distribution z).summable
  rw [(distribution z).tsum_eq] at g
  exact (mul_le_mul_of_nonneg_left g (Real.exp_pos (-z)).le).trans_eq
    (by rw [←Real.exp_add,neg_add_cancel,Real.exp_zero])

theorem factorial (j k : ℕ) :
    j.factorial*k.factorial ≤ (k+1+j).factorial := by
  induction j with
  | zero => simpa using Nat.factorial_le (Nat.le_succ k)
  | succ j h =>
    rw [Nat.factorial_succ,←Nat.add_assoc,Nat.factorial_succ (k+1+j),mul_assoc]
    exact Nat.mul_le_mul (by omega) h

def kernel (z : ℝ) (f : ℕ → ℝ) (k j : ℕ) :=
  z^j*(k.factorial:ℝ)/(k+1+j).factorial * (expect z f-f (k+1+j))

def solve (z : ℝ) (f : ℕ → ℝ) (n : ℕ) := ∑' j, kernel z f (n-1) j

theorem majorant (hz : 0<z) (u : unit f) (k j : ℕ) : ‖kernel z f k j‖ ≤ weight z j := by
  have t : 0≤z^j*(k.factorial:ℝ)/(k+1+j).factorial := by positivity
  have e : |expect z f-f (k+1+j)| ≤ 1 := by
    rw [abs_le];constructor <;> linarith [u (k+1+j),bounded hz u]
  rw [kernel,Real.norm_eq_abs,abs_mul,abs_of_nonneg t,weight]
  refine (mul_le_of_le_one_right t e).trans ?_
  have a : 0<((k+1+j).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  have b : 0<(j.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  field_simp
  rw [mul_comm];exact_mod_cast factorial j k

theorem solution_bound (hz : 0<z) (u : unit f) (i : ℕ) :
    |solve z f i| ≤ Real.exp z := by
  have q := majorant hz u (i-1)
  have r := (distribution z).summable
  have t := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) q r
  rw [solve,←Real.norm_eq_abs,←(distribution z).tsum_eq]
  exact (norm_tsum_le_tsum_norm t).trans (t.tsum_le_tsum q r)

theorem centre_zero (hz : 0<z) (u : unit f) :
    z * solve z f 1 = f 0 - expect z f := by
  let A := fun j => weight z j * expect z f - weight z j * f j
  have s := ((distribution z).summable.mul_right (expect z f)).sub (summable hz u)
  have k : ∑' j, A j=0 := by
    dsimp only [A]
    rw [Summable.tsum_sub ((distribution z).summable.mul_right _) (summable hz u),
      tsum_mul_right,(distribution z).tsum_eq,expect,←mul_assoc,←Real.exp_add,add_neg_cancel,
      Real.exp_zero,one_mul,sub_self]
  rw [s.tsum_eq_zero_add] at k
  have t : z * solve z f 1=∑' j, A (j+1) := by
    rw [solve,←tsum_mul_left]
    apply tsum_congr
    intro j
    simp only [kernel,A,weight,Nat.sub_self,Nat.factorial_zero,Nat.cast_one,zero_add,
      Nat.add_comm 1 j,pow_succ]
    ring
  have v : A 0=expect z f-f 0 := by simp [A,weight]
  rw [t]
  linarith

theorem solution (hz : 0<z) (u : unit f) (i : ℕ) :
    z * solve z f (i+1)-i * solve z f i=f i-expect z f := by
  cases i with
  | zero => simpa using centre_zero hz u
  | succ k =>
    have r := Summable.of_norm_bounded (distribution z).summable (majorant hz u k)
    have t : z * solve z f (k+2)=((k:ℝ)+1)*∑' j, kernel z f k (j+1) := by
      rw [solve,←tsum_mul_left,←tsum_mul_left]
      apply tsum_congr
      intro j
      simp only [kernel,show k+2-1=k+1 by omega,show k+1+1+j=k+1+(j+1) by omega,
        Nat.factorial_succ k,pow_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
      ring
    have a : ((k:ℝ)+1)*kernel z f k 0=expect z f-f (k+1) := by
      simp only [kernel,pow_zero,one_mul,add_zero,Nat.factorial_succ k,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
      have b : 0<(k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
      field_simp
    rw [t,solve,Nat.add_sub_cancel,r.tsum_eq_zero_add,Nat.cast_succ]
    linarith

end
end PetalProbability.Chance
