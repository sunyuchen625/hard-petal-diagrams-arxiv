import ChanceFibre

namespace PetalProbability.Chance
open Finset
open scoped Classical
noncomputable section
variable {m : ℕ}

variable {a : Flag m} {p : P m}

abbrev Config (m : ℕ) := Finset (Flag m)
def hits (p : P m) : Config m := univ.filter fun a => event a p
def rest (a : Flag m) (p : P m) : Config m := hits p \ crowd (supp a)
def trouble (a : Flag m) (p : P m) := ∃ i∈crowd (supp a), event i p
def extra (a : Flag m) (p : P m) := event a p ∧ ∃ i∈crowd (supp a), i≠a ∧ event i p

theorem hit {a : Flag m} : a∈hits p ↔ event a p := by simp [hits]

theorem trouble_bound (h : 10≤m) (a : Flag m) : Pr (trouble a) ≤ 72/N m := by
  have v := union_bound (u:=univ) (A:=trouble a) (crowd (supp a)) (fun p i => event i p)
    (fun _ _ t => t) (fun i _ => marginal h i)
  have z : 0<N m := by linarith [big h]
  exact v.trans ((mul_le_mul_of_nonneg_right
    (show ((crowd (supp a)).card:ℝ) ≤ 18 by exact_mod_cast crowd_card (supp_card a))
    (by positivity)).trans_eq (by ring))

theorem extra_bound (h : 10≤m) (a : Flag m) : Pr (extra a) ≤ 288/(N m)^2 := by
  have v := union_bound (u:=univ) (A:=extra a) ((crowd (supp a)).erase a)
    (fun p i => event i p ∧ event a p)
    (fun p _ ⟨e,i,k,d,t⟩ => ⟨i,mem_erase.mpr ⟨d,k⟩,t,e⟩)
    (fun i k => joint h (mem_erase.mp k).1)
  have z : 0<N m := by linarith [big h]
  have t := (card_le_card (erase_subset a _)).trans (crowd_card (supp_card a))
  exact v.trans ((mul_le_mul_of_nonneg_right
    (show (((crowd (supp a)).erase a).card:ℝ) ≤ 18 by exact_mod_cast t)
    (by positivity)).trans_eq (by ring))

theorem remove (f : ¬trouble a p) : hits p=rest a p := by
  ext i
  rw [rest,mem_sdiff]
  exact ⟨fun h => ⟨h,fun t => f ⟨i,t,hit.mp h⟩⟩,And.left⟩

theorem prune (h : event a p) (f : ¬extra a p) : (hits p).erase a=rest a p := by
  ext i
  rw [rest,mem_sdiff,mem_erase]
  have u : a∈crowd (supp a) := mem_filter.mpr ⟨mem_univ _,fun d =>
    disjoint_left.mp d (ends a).2.1 (ends a).2.1⟩
  exact ⟨fun ⟨k,v⟩ => ⟨v,fun t => f ⟨h,i,t,k,hit.mp v⟩⟩,
    fun ⟨v,t⟩ => ⟨fun e => t (e.symm ▸ u),v⟩⟩

theorem far_rest (a : Flag m) (F : Config m → ℝ) : Far (supp a) (fun p => F (rest a p)) := by
  intro p q h
  dsimp only
  congr 1
  ext i
  by_cases f : Disjoint (supp i) (supp a)
  · simp [rest,hit,crowd,h i f,f]
  simp [rest,crowd,f]

def Test (F : Config m → ℝ) := ∀ s, |F s|≤1

theorem force (h : 10≤m) (a : Flag m) {F : Config m → ℝ} (b : Test F) :
    |mean (fun p => bit (event a p)*F ((hits p).erase a))-
      Pr (event a)*mean (fun p => F (hits p))| ≤ 3456/(N m)^2 := by
  have z : 0<N m := by linarith [big h]
  have k (G : P m → Config m) : Bdd (fun p => bit (event a p)*F (G p)) := by
    intro p
    dsimp only
    by_cases t : event a p
    · rw [yes t,one_mul];exact b _
    simp [t]
  have l := change_on (A:=extra a) (k (fun p => (hits p).erase a)) (k (rest a)) (by
    intro p g
    by_cases v : event a p
    · rw [prune v g]
    simp [v])
  have j := change_on (F:=fun p => F (hits p)) (G:=fun p => F (rest a p))
    (A:=trouble a) (fun _ => b _) (fun _ => b _) (fun p v => congrArg F (remove v))
  have t := together h (supp_card a) (fun _ => b _) (far_rest a F) (ext_event a)
  have u := (mul_le_mul_of_nonneg_left (j.trans (mul_le_mul_of_nonneg_left
    (trouble_bound h a) (by norm_num))) (prob_nn (event a))).trans
      (mul_le_mul_of_nonneg_right (marginal h a) (by positivity))
  have v := t.trans (mul_le_mul_of_nonneg_right (marginal h a) (by positivity))
  have w := l.trans (mul_le_mul_of_nonneg_left (extra_bound h a) (by norm_num))
  rw [←abs_of_nonneg (prob_nn (event a)),←abs_mul,mul_sub] at u
  rw [abs_sub_comm] at u
  refine (abs_sub_le _ _ _).trans ((add_le_add w
    ((abs_sub_le _ _ _).trans (add_le_add v u))).trans_eq ?_)
  ring

end
end PetalProbability.Chance
