import Partners

/-! Binomial moments for a path inside the exchangeable vertex set.
The j-th product below is arbitrary past the packing threshold. The
moment is then zero, and using positive factors avoids division by zero. -/
namespace PetalProbability.Match
open Finset
open scoped Classical
variable {α : Type} {F : Finset α} {R : Finset ℕ} {π : α → ℕ → ℕ}
variable {l n : ℕ}

def hits (σ : ℕ → ℕ) (l : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | n+2 => hits σ l (n+1) + if σ (l+n) = l+n+1 then 1 else 0

def den (r : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => (r-2+1)*den (r-2) j

theorem den_pos (r j : ℕ) : 0 < den r j := by
  induction j generalizing r with
  | zero => simp [den]
  | succ j h => exact Nat.mul_pos (by omega) (h _)

def moment (F : Finset α) (π : α → ℕ → ℕ) (l n j : ℕ) :=
  ∑ p ∈ F, (hits (π p) l n).choose j

theorem hits_last (h : Uniform F π R) (p : α) (hp : p ∈ F)
    (inc : ∀ i<n+2, l+i ∈ R) (last : π p (l+n)=l+n+1) :
    hits (π p) l (n+1)=hits (π p) l n := by
  cases n with
  | zero => rfl
  | succ n =>
    have d : π p (l+n)≠l+n+1 := by
      intro e
      have ke : π p (l+n+1)=l+n := by
        have f:=h.back p hp (l+n) (inc n (by omega))
        rwa [e] at f
      rw [show l+(n+1)=l+n+1 by omega] at last
      omega
    rw [hits,ite_eq_right d,add_zero]

theorem moment_step (h : Uniform F π R) (inc : ∀ i<n+2, l+i ∈ R) (j : ℕ) :
    moment F π l (n+2) (j+1) = moment F π l (n+1) (j+1)
      + moment (onEdge F π (l+n) (l+n+1)) π l n j := by
  unfold moment onEdge
  rw [sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  rw [hits]
  split
  · next t =>
    rw [hits_last h p hp inc t,Nat.choose_succ_succ',add_comm]
  · simp

private theorem path_pascal (n j : ℕ) :
    (n+2-(j+1)).choose (j+1) = (n+1-(j+1)).choose (j+1) + (n-j).choose j := by
  by_cases k : j ≤ n
  · rw [show n+2-(j+1)=n-j+1 by omega,show n+1-(j+1)=n-j by omega,
       Nat.choose_succ_succ',add_comm]
  · rw [Nat.choose_eq_zero_of_lt (show n+2-(j+1)<j+1 by omega),
       Nat.choose_eq_zero_of_lt (show n+1-(j+1)<j+1 by omega),
       Nat.choose_eq_zero_of_lt (show n-j<j by omega),add_zero]

theorem Uniform.moment_eq (h : Uniform F π R) (inc : ∀ i<n, l+i ∈ R) (j : ℕ) :
    moment F π l n j * den R.card j = F.card * (n-j).choose j := by
  induction n using Nat.twoStepInduction generalizing F R j with
  | zero => cases j <;> simp [moment,hits,den]
  | one => cases j <;> simp [moment,hits,den]
  | more n ih it =>
    cases j with
    | zero => simp [moment,den]
    | succ j =>
      let u:=l+n
      let v:=l+n+1
      let T:=(R.erase u).erase v
      let G:=onEdge F π u v
      have a : u ∈ R := inc n (by omega)
      have b : v ∈ R := inc (n+1) (by omega)
      have d : u≠v := by unfold u v; omega
      have e : v ∈ R.erase u := mem_erase.mpr ⟨d.symm,b⟩
      have sz : T.card=R.card-2 := by
        unfold T
        rw [card_erase_of_mem e,card_erase_of_mem a]; omega
      have few : 2 ≤ R.card := by
        have := card_pos.mpr ⟨v,e⟩
        rw [card_erase_of_mem a] at this
        omega
      have xi : ∀ i<n, l+i ∈ T := by
        intro i hi
        exact mem_erase.mpr ⟨by unfold v; omega,mem_erase.mpr
          ⟨by unfold u; omega,inc i (by omega)⟩⟩
      have s := ih (h.remove a b) xi j
      have g : (R.card-1)*G.card=F.card := h.partner a b d
      rw [moment_step h inc,add_mul,it h (fun i hi => inc i (by omega)),
          path_pascal,mul_add]
      refine congrArg (fun x => F.card * (n+1-(j+1)).choose (j+1)+x) ?_
      change moment G π l n j * den R.card (j+1) = _
      change moment G π l n j * den T.card j = G.card * (n-j).choose j at s
      rw [den,show R.card-2+1=R.card-1 by omega,← sz,mul_left_comm,s,
          ← mul_assoc,g]

end PetalProbability.Match
#print axioms PetalProbability.Match.Uniform.moment_eq
