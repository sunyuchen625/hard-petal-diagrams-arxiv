import OrbitPath

namespace PetalProbability.Orbit
open Finset Chance Local Marks Series Lengths Flow HardPetal PetalumaBridge
open scoped Classical
noncomputable section
variable {m : ℕ} {S T D : Finset (H m)} {s : Panel m} {p q : P m}
variable {x y z i j a b u v : H m}
variable {o : Order m} {k t : ℕ}

def extended (x : H m) : Pattern m := insert (x,6) (core x)
theorem three (x : H m) : Specifies (triple x) (extended x) 3 :=
  ((specifies x).extra (e:=(x,6)) (by simp [core]) (by norm_num [Marks.short])).pull
    (fun p t => ⟨t.1,pair_near t.2⟩)

theorem joint (g : x≠y) :
    Specifies (fun p => triple x p ∧ mark y p) (extended x∪core y) 5 :=
  (three x).and (specifies y) (by rw [extended,disjoint_insert_left];exact ⟨by simp [core],distinct g⟩)

theorem nearby_marks (h : 20≤m) :
    Pr (m:=m) conflict ≤12544/(N m)^3 := by
  have v := pos m
  have l (x : H m) : Pr (fun p => ∃ y, x≠y ∧ ¬far x y ∧ mark x p ∧ mark y p)≤49*scale m 4 := by
    have a : (((close x).erase x).card:ℝ)≤49 := by
      exact_mod_cast (card_le_card (erase_subset ..)).trans (close_count x)
    refine (union_bound ((close x).erase x) (fun p y => mark x p ∧ mark y p)
      ?_ (fun _ t => Marks.together h (mem_erase.mp t).1.symm)).trans
      (mul_le_mul_of_nonneg_right a (scale_pos ..).le)
    exact fun p _ ⟨y,k,e,w⟩ => ⟨y,mem_erase.mpr ⟨k.symm,near_iff.mpr e⟩,w⟩
  exact (all_heights (fun p x => ∃ y, x≠y ∧ ¬far x y ∧ mark x p ∧ mark y p) l).trans_eq
    (by unfold scale;field_simp;ring)

theorem mixed (h : 20≤m) :
    Pr (m:=m) companion ≤1024/(N m)^3 := by
  have v := pos m
  let F := fun p (x y : H m) => x≠y ∧ triple x p ∧ mark y p
  have e (x y) : Pr (fun p => F p x y) ≤ scale m 5 := by
    by_cases d : x=y
    · exact le_const (scale_pos ..).le fun p _ => by
        rw [no (fun k => k.1 d)];exact (scale_pos ..).le
    exact (Series.le (fun _ t => t.2)).trans ((joint d).cost h (by decide))
  exact (all_heights (fun p x => ∃ y, F p x y) (fun x => all_heights
    (fun p y => F p x y) (e x))).trans_eq (by unfold scale;field_simp;ring)

def K := upperLimit+(12544+(4096+1024))

theorem exceptional (h : 20≤m) : Pr (m:=m) exception ≤ K/(N m)^3 := by
  refine (orPr ..).trans (le_trans (add_le_add (large_cost h)
    ((orPr ..).trans (add_le_add (nearby_marks h) ((orPr ..).trans
    (add_le_add (multi_cost h) (mixed h)))))) ?_)
  rw [K];exact le_of_eq (by ring)

end
end PetalProbability.Orbit
