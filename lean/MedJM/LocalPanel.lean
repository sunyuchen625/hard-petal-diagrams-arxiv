import LocalOff

namespace PetalProbability.Local
open Finset Chance
open scoped Classical
noncomputable section
variable {m : ℕ} {S T D : Finset (H m)} {s : Panel m} {p q : P m}
variable {x y z i j : H m}

theorem pool_eq (f : Free s S) (u : p∈s) : s.filter (·∈pool S p)=pool S p := by
  ext q
  exact mem_filter.trans ⟨And.right,fun h => ⟨(iff_of_eq (f (inside.mp h))).mpr u,h⟩⟩

theorem average (f : Free s S) (F : P m → ℝ) :
    avg s (fun p => avg (pool S p) F)=avg s F := by
  let k := fun (p : P m) (i : ↥S) => p i
  refine Eq.trans (same ?_) (partition s k F)
  intro p u
  rw [←pool_eq f u]
  congr 1
  ext q
  simp only [mem_filter,inside]
  exact and_congr_right fun _ => ⟨fun t => funext fun i => t i i.property,
    fun t i a => congrFun t ⟨i,a⟩⟩

theorem vary (h : 20≤m) (d : S.card≤17) (f : Free s S) (u : s.Nonempty) :
    |avg s (fun p => bit (off S p))-Pr (off S)| ≤ 3264/N m := by
  have v := pos m
  unfold Pr
  rw [←average f,←const u (mean _),←Chance.sub]
  exact (abs_avg ..).trans (le_const (by positivity)
    fun p _ => distant h d (fun q => by rw [abs_of_nonneg (nn _)];exact small _) (far_off S) p)

def loose (S : Finset (H m)) (i : H m) := i∉S ∨ i+1∉S
theorem loose_of (t : i∉touch S) : loose S i :=
  .inl fun b => t (within.mpr (.inl b))

theorem restrict_off (h : 20≤m) (d : S.card≤17) (b : D.card≤17) (f : Free s S)
    (v : ∀ i ∉ touch D, loose S i) :
    |avg s (fun p => bit (off D p))-avg s (fun p => bit (off S p))| ≤ 408/N m := by
  let t := (touch S ∪ touch D).filter (loose S)
  let E := fun p => ∃ i ∈ t, edge i p
  have w : ((t.card):ℝ) ≤ 102 := by
    have z := (card_filter_le _ (loose S)).trans (card_union_le (touch S) (touch D))
    exact_mod_cast z.trans (by have := bound S;have := bound D;omega : (touch S).card+(touch D).card≤102)
  have g (p : P m) (_ : p∈s) (a : ¬E p) : off D p ↔ off S p := by
    constructor
    · exact fun y i k e => y i (fun l => a ⟨i,mem_filter.mpr
        ⟨mem_union_right _ l,loose_of k⟩,e⟩) e
    exact fun y i k e => y i (fun l => a ⟨i,mem_filter.mpr
      ⟨mem_union_left _ l,v i k⟩,e⟩) e
  have z := pos m
  exact (change g).trans ((union_bound (A:=E) (u:=s) t (fun p i => edge i p) (fun _ _ a => a)
    (fun i l => either h f (by omega) (apart i).symm (mem_filter.mp l).2)).trans
      ((mul_le_mul_of_nonneg_right w (by positivity)).trans_eq (by ring)))

/-- Conditional avoidance away from the pins. The omitted region may differ
from the pin set, provided it hides every fully pinned edge. -/
theorem remote (h : 20≤m) (d : S.card≤17) (b : D.card≤17) (f : Free s S) (u : s.Nonempty)
    (v : ∀ i ∉ touch D, loose S i) :
    |avg s (fun p => bit (off D p))-c| ≤ 3900/N m := by
  refine (abs_sub_le _ _ _).trans ((add_le_add (restrict_off h d b f v) (le_refl _)).trans ?_)
  refine (add_le_add (le_refl _) ((abs_sub_le _ _ _).trans
    (add_le_add (vary h d f u) ((abs_sub_le _ _ _).trans
      (add_le_add (separated h d) (baseline h)))))).trans ?_
  have := pos m
  field_simp
  norm_num

end
end PetalProbability.Local
