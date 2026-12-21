import MarksPattern

namespace PetalProbability.Marks
open Finset Chance Local
open scoped Classical
noncomputable section
variable {m : ℕ} {S T D : Finset (H m)} {s : Panel m} {p q : P m}
variable {x y z i j a b u v : H m}

theorem joint (A B : P m → Prop) :
    Pr (fun p => A p ∧ B p)=Pr A*avg (univ.filter A) (fun p => bit (B p)) := by
  unfold Pr mean;simp only [←and_mul];rw [Chance.restrict]

theorem conditional (h : 20≤m) {B : P m → Prop} {k : ℕ}
    (a : Pr (fun p => mark x p ∧ B p) ≤ scale m (k+2)) :
    avg (room x) (fun p => bit (B p)) ≤ 16*scale m k := by
  rw [joint,mark_prob h,←panel] at a
  have t := pos m
  have u := positive h 2 (by norm_num)
  have v := positive h 4 (by norm_num)
  rw [one_div,inv_mul_le_iff₀ (by positivity : 0<(N m-2)*(N m-4))] at a
  refine a.trans ?_
  rw [scale,scale,pow_add,mul_comm ((4/N m:ℝ)^k),←mul_assoc]
  have y : (N m-2)*(N m-4)*(4/N m)^2 ≤ 16 := by field_simp;nlinarith
  exact mul_le_mul_of_nonneg_right y (by positivity)

theorem one (h : 20≤m) (x i : H m) :
    avg (room x) (fun p => bit (edge i p))≤64/N m := by
  have a := (specifies x).extra (unit_free i x) (by norm_num [unit,short])
  refine (conditional (k:=1) h ((a.pull (B:=fun p => mark x p ∧ edge i p)
    (fun p k => ⟨k.1,(unit_edge p i).mpr k.2⟩)).cost h (by decide))).trans_eq ?_
  rw [scale];ring

theorem two (h : 20≤m) (x : H m) (d : i≠j) :
    avg (room x) (fun p => bit (edge i p ∧ edge j p))≤256/(N m)^2 := by
  have a := (specifies x).extra (unit_free i x) (by norm_num [unit,short])
  have b := a.extra (e:=unit j) (by simp [unit,core,d.symm]) (by norm_num [unit,short])
  refine (conditional (k:=2) h ((b.pull (B:=fun p => mark x p ∧ edge i p ∧ edge j p)
    (fun p k => ⟨⟨k.1,(unit_edge p i).mpr k.2.1⟩,(unit_edge p j).mpr k.2.2⟩)).cost h
      (by decide))).trans_eq ?_
  rw [scale];ring

theorem regular (h : 20≤m) (x : H m) : mild (window x) (room x) := by
  have t := pos m
  have b : ((fixed (window x)).card:ℝ)≤5 := by
    exact_mod_cast (few_fixed (window x)).trans_eq (shape h x).count
  constructor
  · refine (upper (u:=room x) (t:=fixed (window x)) (F:=fun p i => edge i p)
      (fun i _ => one h x i)).trans ?_
    field_simp;linarith
  refine (second (u:=room x) (t:=fixed (window x)) (F:=fun p i => edge i p) (v:=256/(N m)^2)
    (by positivity) (fun _ _ _ _ k => two h x k)).trans ?_
  field_simp
  nlinarith [pow_le_pow_left₀ (by positivity) b 2]

/-- The cancellation in S4, conditional on one marked start. -/
theorem cancellation (h : 20≤m) (x : H m) :
    |rate (room x)-Events.avoid m|≤46000000/(N m)^2 :=
  comparison h ((shape h x).count.le.trans (by decide)) (solid h x) (samples x)
    ((shape h x).exists h) (regular h x) (mean_eq h x)

end
end PetalProbability.Marks
