import OrbitPreimage

namespace PetalProbability.Orbit
open Finset Chance Local Marks Series Lengths Flow HardPetal PetalumaBridge
open scoped Classical
noncomputable section
variable {m : ℕ} {S T D : Finset (H m)} {s : Panel m} {p q : P m}
variable {x y z i j a b u v : H m}
variable {o : Order m} {k t : ℕ}

def twoRisk (x y : H m) (p : P m) := mark x p ∧ mark y p ∧ (exception p ∨ hitEither x y p)

theorem risk (h : 20≤m) (d : x≠y) :
    Pr (twoRisk x y) ≤ Pr (fun p => mark x p ∧ mark y p ∧ exception p)+42*scale m 5 := by
  have b (z : H m) := edge_cost h ((specifies x).and (specifies y) (distinct d))
    (by decide) (fun i => by simp [unit_free]) z
  have c : Pr (fun p => mark x p ∧ mark y p ∧ hitEither x y p) ≤ 42*scale m 5 := by
    refine (Series.le ?_).trans ((orPr ..).trans ((add_le_add (b x) (b y)).trans_eq (by ring)))
    exact fun _ ⟨a,t,u⟩ => u.imp (fun w => ⟨⟨a,t⟩,w⟩) (fun w => ⟨⟨a,t⟩,w⟩)
  refine (Series.le ?_).trans ((orPr ..).trans (add_le_add (le_refl _) c))
  exact fun _ ⟨a,t,u⟩ => u.imp (fun w => ⟨a,t,w⟩) (fun w => ⟨a,t,w⟩)

theorem pair_cost (h : 20≤m) :
    Pr (m:=m) twoMarks ≤ 4*(toll m+43008/(N m)^3) := by
  have a := sumPr (univ : Finset (H m)) (fun p x => ∃ y, x≠y ∧ back (four x y) (twoRisk x y) p)
    (A:=twoMarks) (fun _ ⟨x,b⟩ => ⟨x,mem_univ _,b⟩)
  have z := pos m
  have l : (∑ x : H m, ∑ _∈univ.erase x, 42*scale m 5) ≤43008/(N m)^3 := by
    refine (sum_all (r:=N m*(42*scale m 5)) ?_).trans_eq (by unfold scale;field_simp;ring)
    intro i
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_univ _)).trans_eq (size m))
      (mul_nonneg (by norm_num) (scale_pos ..).le)
  refine a.trans (le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add (second_weight m) l)
    (by norm_num)))
  rw [←sum_add_distrib,mul_sum]
  refine sum_le_sum (fun x _ => ?_)
  rw [←sum_add_distrib,mul_sum]
  refine (sumPr (univ.erase x) (fun p y => back (four x y) (twoRisk x y) p)
    (fun _ ⟨y,d,b⟩ => ⟨y,mem_erase.mpr ⟨d.symm,mem_univ _⟩,b⟩)).trans (sum_le_sum ?_)
  intro y u
  have k := cost (size_four x y) (twoRisk x y)
  push_cast at k
  exact k.trans (mul_le_mul_of_nonneg_left (risk h (mem_erase.mp u).1.symm) (by norm_num))

def overhead := K+12*(2*K+4096)+204288

theorem difference (h : 20≤m) :
    |Pr (m:=m) Flow.exit - Pr (m:=m) immediate| ≤ overhead/(N m)^3 := by
  have w := toll_bound h
  refine (exceptions (E:=fun p => exception p ∨ alone p ∨ twoMarks p ∨ nestedMarks p)
    (fun p u => ⟨fun a => by by_contra t;exact u (all_cases h a t),immediate_exit h⟩)).trans ?_
  refine (orPr ..).trans (le_trans (add_le_add (exceptional h) ((orPr ..).trans
    (add_le_add (solo m) ((orPr ..).trans (add_le_add (pair_cost h) (together h)))))) ?_)
  rw [overhead]
  simp only [div_eq_mul_inv] at w ⊢
  linarith

end
end PetalProbability.Orbit
