import DinnerInclusion

namespace PetalProbability.Dinner
open Finset Chance
open scoped Classical
noncomputable section
variable {m : ℕ}

variable {k j : ℕ} {S T : Finset (H m)}

def endsOf (S : Finset (H m)) := S ∪ S.image (·+1)

theorem to_runs (S T : Finset (H m)) :
    T ⊆ runs S ↔ includeAll (endsOf T) S := by
  simp only [includeAll,endsOf,union_subset_iff,image_subset_iff]
  exact ⟨fun t => ⟨fun _ a => (mem_filter.mp (t a)).1,fun _ a => (mem_filter.mp (t a)).2⟩,
    fun ⟨g,h⟩ _ a => mem_filter.mpr ⟨g a,h _ a⟩⟩

theorem ends_size (T : Finset (H m)) :
    (endsOf T).card+(runs T).card=2*T.card := by
  have inj : Function.Injective (fun x : H m => x+1) := fun _ _ e => add_right_cancel e
  have e : T∩T.image (·+1)=(runs T).image (·+1) := by
    ext i
    constructor
    · intro h
      obtain ⟨k,b⟩ := mem_inter.mp h
      obtain ⟨x,v,rfl⟩ := mem_image.mp b
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨v,k⟩,rfl⟩
    intro h
    obtain ⟨x,v,rfl⟩ := mem_image.mp h
    exact mem_inter.mpr ⟨(mem_filter.mp v).2,mem_image_of_mem _ (mem_filter.mp v).1⟩
  have g := card_union_add_card_inter T (T.image (·+1))
  rw [e,card_image_of_injective _ inj,card_image_of_injective _ inj,←two_mul] at g
  exact g

theorem runs_lt (h : T.card<n m) (v : 0<T.card) : (runs T).card<T.card := by
  obtain ⟨x,a,b⟩ := pick (card_pos.mp v) h
  let R := (runs T).image (·+1)
  have z : R ⊆ T := by
    intro i t
    obtain ⟨y,u,rfl⟩ := mem_image.mp t
    exact (mem_filter.mp u).2
  have k : x∉R := by
    intro t
    obtain ⟨i,w,e⟩ := mem_image.mp t
    exact b _ (mem_filter.mp w).1 e
  have u := card_le_card (show insert x R ⊆ T from insert_subset a z)
  rw [card_insert_of_notMem k] at u
  have l : R.card=(runs T).card :=
    card_image_of_injective _ (fun _ _ e => add_right_cancel e)
  omega

def raw (m k j : ℕ) := ∑ S ∈ arrays m k, ((runs S).card.choose j:ℝ)
def momentRuns (m k j : ℕ) := avg (arrays m k) fun S => ((runs S).card.choose j:ℝ)

theorem raw_eq (m k j : ℕ) : raw m k j=((n m).choose k:ℝ)*momentRuns m k j := by
  rw [momentRuns,←array_card,factor];rfl

theorem sum_runs (S : Finset (H m)) (j : ℕ) :
    ((runs S).card.choose j:ℝ) = ∑ T∈arrays m j, bit (includeAll (endsOf T) S) := by
  have t : (arrays m j).filter (fun T => includeAll (endsOf T) S)=(runs S).powersetCard j := by
    ext T
    rw [mem_filter,member,mem_powersetCard,to_runs,and_comm]
  rw [←card_powersetCard,←t]
  simp [bit]

theorem probability_runs (h : k≤n m) (j : ℕ) :
    momentRuns m k j=∑ T∈arrays m j, percent m k (endsOf T).card := by
  simp only [momentRuns,sum_runs,sums,include_prob h]

def extensions (m k l : ℕ) := if l≤k then (((n m-l).choose (k-l)):ℝ) else 0

theorem sum_extension (m k j : ℕ) :
    raw m k j=∑ T∈arrays m j, extensions m k (endsOf T).card := by
  simp only [raw,sum_runs]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro T _
  unfold extensions
  split
  · next e => rw [←falling _ e];simp [bit]
  · next e =>
    exact sum_eq_zero (fun S a => no (fun v => e ((member.mp a) ▸ card_le_card v)))

end
end PetalProbability.Dinner
