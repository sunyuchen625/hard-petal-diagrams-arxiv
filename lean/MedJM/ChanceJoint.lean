import ChancePoisson

namespace PetalProbability.Chance
open Finset
open scoped Classical
noncomputable section
variable {m : ℕ}

def independent (F : ℕ → ℕ → ℝ) :=
  expect 1 fun y => expect 2 fun x => F x y
def K := (Real.exp 2+Real.exp 1)*3460

theorem marginalize (h : 10≤m) (b : Bool) (F : ℕ → ℕ → ℝ) (u : ∀ y, unit (fun x => F x y)) :
    |mean (m:=m) (fun p => F (W b p) (W (!b) p)) -
      mean (m:=m) (fun p => expect (lam b) (fun x => F x (W (!b) p)))| ≤
        Real.exp (lam b)*(3460/N m) := by
  have z : 0<lam b := by cases b <;> norm_num [lam]
  have t := equation h b (F:=fun x y => solve (lam b) (fun i => F i y) x)
    (Real.exp_pos (lam b)) (fun i j => solution_bound z (u j) i)
  rw [mean,mean,←sub]
  simp_rw [solution z (u _)] at t
  exact t

/-- Uniform in the test, including tests that depend on the size. -/
theorem approximation (h : 10≤m) (F : ℕ → ℕ → ℝ) (u : ∀ y, unit (fun x => F x y)) :
    |mean (m:=m) (fun p => F (X p) (Y p))-independent F| ≤ K/N m := by
  let G := fun y => expect 2 (fun x => F x y)
  have k : unit G := fun y => bounded (by norm_num : (0:ℝ)<2) (u y)
  have g : |mean (m:=m) (fun p => G (Y p))-mean (m:=m) (fun _ => independent F)| ≤
      Real.exp 1*(3460/N m) := marginalize h true (fun y _ => G y) (fun _ => k)
  have e : mean (m:=m) (fun _ => independent F)=independent F := const univ_nonempty _
  rw [e] at g
  exact (abs_sub_le _ _ _).trans ((add_le_add (marginalize h false F u) g).trans_eq
    (by change Real.exp 2*_+_= _;unfold K;ring))

theorem tv (h : 10≤m) (A : ℕ → ℕ → Prop) :
    |Pr (m:=m) (fun p => A (X p) (Y p))-independent (fun x y => bit (A x y))| ≤ K/N m :=
  approximation h (fun x y => bit (A x y)) (fun y x => ⟨nn (A x y),small (A x y)⟩)

theorem exp0 (z c : ℝ) :
    expect z (fun i => bit (i=0)*c) = Real.exp (-z)*c := by
  unfold expect
  rw [tsum_eq_single 0]
  · simp [weight]
  intro b h
  simp [h]

theorem simple (h : 10≤m) (Ytest : ℕ → Prop) :
    |Pr (m:=m) (fun p => X p=0 ∧ Ytest (Y p)) -
      expect 1 (fun y => bit (Ytest y) * Real.exp (-2))| ≤ K/N m := by
  have t := tv h (fun x y => x=0 ∧ Ytest y)
  simp only [independent,←and_mul,exp0] at t
  simpa only [mul_comm (Real.exp (-2))] using t

def empty (p : P m) := X p=0 ∧ Y p=0
def few (p : P m) := X p=0 ∧ Y p≤1

theorem no_short (h : 10≤m) :
    |Pr (m:=m) empty-Real.exp (-3)| ≤ K/N m := by
  have t := simple h (·=0)
  rw [exp0,←Real.exp_add,show (-1:ℝ)+ -2= -3 by norm_num] at t
  exact t

theorem at_most_one (h : 10≤m) :
    |Pr (m:=m) few-2*Real.exp (-3)| ≤ K/N m := by
  have t := simple h (·≤1)
  have e : expect 1 (fun y => bit (y≤1)*Real.exp (-2))=2*Real.exp (-3) := by
    unfold expect
    rw [tsum_eq_sum (s:={0,1})]
    · norm_num [weight,bit]
      rw [show (-3:ℝ)= -1+ -2 by norm_num,Real.exp_add]
      ring
    intro k v
    have a : ¬k≤1 := by simp at v;omega
    dsimp only
    rw [no a,zero_mul,mul_zero]
  rw [e] at t
  exact t

end
end PetalProbability.Chance
