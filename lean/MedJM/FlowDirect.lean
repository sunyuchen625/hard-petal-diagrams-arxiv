import FlowDouble

namespace PetalProbability.Flow
open Finset Chance Local Marks Series Lengths HardPetal PetalumaBridge
open scoped Classical
noncomputable section
variable {m : ℕ} {S T D : Finset (H m)} {s : Panel m} {p q : P m}
variable {x y z i j a b u v : H m}
variable {o : Order m} {k t : ℕ}

theorem leading (h : 20≤m) (x : H m) :
    |jointClear (out x)-6*Local.c/(N m)^3|≤1055120/(N m)^4 := by
  have g := big (show 10≤m by omega)
  have v := pos m
  have k := Marks.positive h 1 (by norm_num)
  have d : |6/(N m-1)*Pr (mark x)-6/(N m)^3|≤400/(N m)^4 := by
    have a := multiply (show 0≤6/(N m-1) by positivity) (mark_order h x)
    rw [mul_sub] at a
    have b : |6/(N m-1)*(1/(N m)^2)-6/(N m)^3|≤12/(N m)^4 := by
      rw [abs_le]
      constructor <;> field_simp <;> linarith
    exact (tri a b).trans (by field_simp;linarith)
  have u := (multiply c_range.1.le d).trans (mul_le_of_le_one_left (by positivity) c_range.2)
  rw [mul_sub,show Local.c*(6/(N m)^3)=6*Local.c/(N m)^3 by ring] at u
  exact (tri (estimate h x) u).trans_eq (by ring)

theorem direct (h : 20≤m) :
    |Pr (m:=m) immediate-6*Local.c/(N m)^2|≤1135120/(N m)^3 := by
  have v := pos m
  have a := bound_sum_all (F:=fun x => jointClear (out x)) (leading h)
  rw [show N m*(6*Local.c/(N m)^3)=6*Local.c/(N m)^2 by field_simp] at a
  exact (tri (duplicates h) a).trans_eq (by field_simp;ring)

end
end PetalProbability.Flow
