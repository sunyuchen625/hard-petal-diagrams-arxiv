import FlowRealize

namespace PetalProbability.Flow
open Finset Chance Local Marks Series Lengths HardPetal PetalumaBridge
open scoped Classical
noncomputable section
variable {m : ℕ} {S T D : Finset (H m)} {s : Panel m} {p q : P m}
variable {x y z i j a b u v : H m}
variable {o : Order m} {k t : ℕ}

section
variable (h : 20≤m) (x : H m)
include h

theorem sm_rules : sm x (x▹1)=x▹2 ∧ sm x (x▹2)=x▹1 ∧
    sm x (x▹4)=x▹5 ∧ sm x (x▹5)=x▹4 := by
  have g (i : H m) := eval (short h x) i
  simp only [step] at g
  unfold sm
  have a := shape h x
  rw [g,g,g,g]
  norm_num
  simp [a.av.symm,a.uv.symm,a.ab.symm,a.bu,a.bv]

theorem lg_rules : lg x x=x▹1 ∧ lg x (x▹1)=x ∧
    lg x (x▹5)=x▹6 ∧ lg x (x▹6)=x▹5 := by
  have t := long h x
  have g (i : H m) := eval t i
  simp only [step] at g
  have b := right_out h x
  have j : x▹1≠x▹5 := (shape h x).ab
  have k : x▹6≠x▹1 := fun e => b (by rw [e];simp [window,five])
  have d : x▹6≠x▹5 := fun e => b (by rw [e];simp [window,five])
  have e := t.sep
  have u := t.left
  rw [step] at u
  unfold lg
  rw [g,g,g,g,←at1]
  norm_num
  simp [j.symm,e.symm,u.symm,k,d]

theorem sm_other {i : H m} (a : i≠x▹1) (b : i≠x▹2) (d : i≠x▹4) (e : i≠x▹5) :
    sm x i=i := by
  rw [sm,eval (short h _),step,step]
  exact (ite_eq_right a).trans ((ite_eq_right b).trans ((ite_eq_right d).trans (ite_eq_right e)))

theorem lg_other {i : H m} (a : i≠x) (b : i≠x▹1) (d : i≠x▹5) (e : i≠x▹6) :
    lg x i=i := by
  rw [lg,eval (long h _),step,←at1]
  exact (ite_eq_right a).trans ((ite_eq_right b).trans ((ite_eq_right d).trans (ite_eq_right e)))

theorem sm_fixed : sm x x=x ∧ sm x (x▹3)=x▹3 ∧ sm x (x▹6)=x▹6 := by
  have a : sm x (x▹0)=x▹0 := by apply sm_other h <;> apply neq h <;> decide
  rw [at0] at a
  exact ⟨a,by apply sm_other h <;> apply neq h <;> decide,
    by apply sm_other h <;> apply neq h <;> decide⟩

theorem lg_fixed : lg x (x▹2)=x▹2 ∧ lg x (x▹3)=x▹3 ∧ lg x (x▹4)=x▹4 := by
  have y {n : ℕ} (t : n≤4) (k : 2≤n) : x▹n≠x :=
    by simpa only [at0] using neq h x (by omega : n≤40) (show 0≤40 by decide) (by omega)
  exact ⟨lg_other h x (y (by decide) (by decide)) (by apply neq h <;> decide)
      (by apply neq h <;> decide) (by apply neq h <;> decide),
    lg_other h x (y (by decide) (by decide)) (by apply neq h <;> decide)
      (by apply neq h <;> decide) (by apply neq h <;> decide),
    lg_other h x (y (by decide) (by decide)) (by apply neq h <;> decide)
      (by apply neq h <;> decide) (by apply neq h <;> decide)⟩
end

end
end PetalProbability.Flow
