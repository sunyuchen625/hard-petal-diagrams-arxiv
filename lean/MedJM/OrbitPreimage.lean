import OrbitWeighted

namespace PetalProbability.Orbit
open Finset Chance Local Marks Series Lengths Flow HardPetal PetalumaBridge
open scoped Classical
noncomputable section
variable {m : ℕ} {S T D : Finset (H m)} {s : Panel m} {p q : P m}
variable {x y z i j a b u v : H m}
variable {o : Order m} {k t : ℕ}

theorem invariant (e : Motion m) (F : P m → Prop) :
    Pr (fun p => F (e p))=Pr F := by
  unfold Pr mean avg
  congr 1
  exact Equiv.sum_comp e (fun p => bit (F p))

theorem cost {W : Bag m} {c : ℕ} (w : W.card≤c) (F : P m → Prop) :
    Pr (back W F) ≤ c*Pr F := by
  refine (union_bound W (fun p e => F (e p)) ?_
    (fun e _ => (invariant e F).le)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr w) (prob_nn _))
  rintro p _ ⟨_,⟨e,k,rfl⟩,a⟩
  exact ⟨e,k,a⟩

theorem edge_cost {F : P m → Prop} {G : Pattern m} (h : 20≤m) (l : Specifies F G k)
    (d : k≤9) (t : ∀ i, Marks.unit i∉G) (x : H m) :
    Pr (fun p => F p ∧ hitNear x p) ≤ 21*scale m (k+1) := by
  have g : ((touch (halo x)).card:ℝ)≤21 := by
    exact_mod_cast (bound (halo x)).trans (Nat.mul_le_mul_left 3 (radius x))
  refine (union_bound (touch (halo x)) (fun p i => F p ∧ edge i p)
    ?_ ?_).trans (mul_le_mul_of_nonneg_right g (scale_pos ..).le)
  · exact fun _ _ ⟨a,i,e,b⟩ => ⟨_,e,a,b⟩
  intro i _
  exact ((l.extra (t i) (by norm_num [Marks.short,Marks.unit])).pull
    (B:=fun p => F p ∧ edge i p) (fun _ a => ⟨a.1,(unit_edge ..).mpr a.2⟩)).cost h (by omega)

theorem solo (m : ℕ) : Pr (m:=m) alone ≤ 2*toll m := by
  have a := sumPr (univ : Finset (H m))
    (fun p x => back (two x) (fun q => mark x q ∧ exception q) p)
    (A:=alone) (fun _ ⟨x,b⟩ => ⟨x,mem_univ _,b⟩)
  refine a.trans (le_trans ?_ (mul_le_mul_of_nonneg_left (first_weight m) (by norm_num)))
  rw [mul_sum]
  exact sum_le_sum (fun i _ => by simpa using cost (size_two i) (fun q => mark i q ∧ exception q))

theorem together (h : 20≤m) :
    Pr (m:=m) nestedMarks ≤ 6*(toll m+5376/(N m)^3) := by
  have a := sumPr (univ : Finset (H m))
    (fun p x => back (six x) (fun q => triple x q ∧ (exception q ∨ hitNear x q)) p)
    (A:=nestedMarks) (fun _ ⟨x,b⟩ => ⟨x,mem_univ _,b⟩)
  have y (x : H m) :
      Pr (fun p => triple x p ∧ (exception p ∨ hitNear x p)) ≤
        Pr (fun p => mark x p ∧ exception p)+21*scale m 4 := by
    have u := edge_cost h (three x) (by decide)
      (fun i => by simp [Marks.unit,extended,core]) x
    exact (Series.le (fun _ ⟨r,v⟩ => v.imp (fun g => ⟨r.1,g⟩) (fun g => ⟨r,g⟩))).trans
      ((orPr ..).trans (add_le_add (le_refl _) u))
  have l : (∑ _ : H m, 21*scale m 4)≤5376/(N m)^3 := by
    have := pos m
    rw [sum_const,nsmul_eq_mul,card_univ,size,scale];exact le_of_eq (by field_simp;ring)
  refine a.trans (le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add (first_weight m) l)
    (by norm_num)))
  rw [←sum_add_distrib,mul_sum]
  refine sum_le_sum (fun i _ => ?_)
  have k := cost (size_six i) (fun q => triple i q ∧ (exception q ∨ hitNear i q))
  push_cast at k
  exact k.trans (mul_le_mul_of_nonneg_left (y i) (by norm_num))

end
end PetalProbability.Orbit
