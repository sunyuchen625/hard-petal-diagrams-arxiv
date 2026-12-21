import ChanceLong

namespace PetalProbability.Chance
open Finset
open scoped Classical
noncomputable section
variable {m : ℕ}

variable {x y z : H m} {p : P m} {j : ℕ} {A B : P m → Prop}

theorem subpr (h : ∀ p, A p → B p) : Pr A ≤ Pr B := mono fun p _ => bit_le (h p)
theorem orPr (A B : P m → Prop) : Pr (fun p => A p ∨ B p) ≤ Pr A+Pr B := by
  unfold Pr mean
  rw [←add]
  apply mono
  intro p _
  by_cases a : A p
  · rw [yes a,yes (Or.inl a : A p ∨ B p)]
    linarith [nn (B p)]
  simp [a]

theorem all_heights (A : P m → H m → Prop) {L : ℝ}
    (h : ∀ x, Pr (fun p => A p x) ≤ L) : Pr (fun p => ∃ x, A p x) ≤ N m*L := by
  rw [←size,←card_univ]
  exact union_bound _ A (fun _ _ ⟨x,u⟩ => ⟨x,mem_univ _,u⟩) (fun x _ => h x)

theorem sumPr {α : Type} (s : Finset α) (F : P m → α → Prop)
    (g : ∀ p, A p → ∃ i ∈ s, F p i) :
    Pr A ≤ ∑ i ∈ s, Pr (fun p => F p i) := by
  unfold Pr mean
  rw [←sums]
  apply mono
  intro p _
  by_cases e : A p
  · obtain ⟨i,k,t⟩ := g p e
    rw [yes e,←yes t]
    exact single_le_sum (f:=fun i => bit (F p i)) (fun _ _ => nn _) k
  rw [no e]
  exact sum_nonneg fun _ _ => nn _

def distant (x z : H m) (p : P m) :=
  ∃ y, 4≤gap x y ∧ gap x y ≤ m+1 ∧ loose x y z p

theorem distant_bound (h : 10≤m) (x z : H m) :
    Pr (distant x z) ≤ 128/(N m)^3 := by
  let F := fun (p : P m) j =>
    level x (other x (2*(j+2))) z (j+2) p ∨ level x (other x (2*(j+2)+1)) z (j+2) p
  have d := sumPr (A:=distant x z) (range ((m+1)/2-1)) F (by
    rintro p ⟨y,k,l,t⟩
    obtain ⟨j,e,b⟩ := even t
    refine ⟨j-2,mem_range.mpr (by omega),?_⟩
    unfold F
    rw [show j-2+2=j by omega]
    rcases b with i|i
    · left;rw [←i,←index (mate_ne t.1).1];exact ⟨t,e⟩
    · right;rw [←i,←index (mate_ne t.1).1];exact ⟨t,e⟩)
  have zN : 0<N m-2 := by linarith [big h]
  have v : 0<N m := by linarith [big h]
  refine d.trans ?_
  calc
    _ ≤ ∑ j ∈ range ((m+1)/2-1), (2/(N m-2))*f (m+1) (j+2) := by
      apply sum_le_sum
      intro j k
      have := mem_range.mp k
      have a : j+2≤m+1 := by omega
      exact (orPr ..).trans ((add_le_add (level_bound _ _ _ a) (level_bound _ _ _ a)).trans_eq
        (by ring))
    _ ≤ 2/(N m-2)*(8/((N m-4)*(N m-1))) := by
      rw [←mul_sum]
      have b := sharpTail (m:=m+1) (by omega)
      push_cast at b
      rw [show 2*((m:ℝ)+1)-1=N m-4 by unfold N;ring,
        show 2*((m:ℝ)+1)+2=N m-1 by unfold N;ring] at b
      exact mul_le_mul_of_nonneg_left b (by positivity)
    _ ≤ _ := by
      have l : 0<N m-4 := by linarith [big h]
      have k : 0<N m-1 := by linarith [big h]
      have u : N m^3 ≤ 2*(N m-2)*(2*(N m-4))*(2*(N m-1)) := by
        rw [pow_succ,sq]
        gcongr <;> linarith [big h]
      field_simp
      linarith

def stray (p : P m) :=
  ∃ x y z, 2≤gap x y ∧ gap x y ≤ m+1 ∧ loose x y z p

theorem stray_bound (h : 10≤m) : Pr (m:=m) stray ≤ 416/N m := by
  have t : 0<N m := by linarith [big h]
  let A := fun p : P m => ∃ x, small_side x (other x 2) p ∨ small_side x (other x 3) p
  let B := fun p : P m => ∃ x z, distant x z p
  have a : Pr A ≤ N m*(144/(N m)^2+144/(N m)^2) :=
    all_heights _ (fun _ => (orPr ..).trans
      (add_le_add (small_side_bound h _ _) (small_side_bound h _ _)))
  have b : Pr B ≤ N m*(N m*(128/(N m)^3)) :=
    all_heights _ (fun x => all_heights _ (distant_bound h x))
  refine (subpr (B:=fun p => A p ∨ B p) ?_).trans
    ((orPr ..).trans ((add_le_add a b).trans_eq (by field_simp;ring)))
  rintro p ⟨x,y,z,l,k,w⟩
  by_cases v : 4≤gap x y
  · exact Or.inr ⟨x,z,y,v,k,w⟩
  left
  refine ⟨x,?_⟩
  have e := index (mate_ne w.1).1
  rcases (show gap x y=2 ∨ gap x y=3 by omega) with r|r
  · left;rw [r] at e;rw [←e];exact ⟨l,by omega,_,w⟩
  · right;rw [r] at e;rw [←e];exact ⟨l,by omega,_,w⟩

def overlap (p : P m) := ∃ i, extra i p

theorem overlap_bound (h : 10≤m) : Pr (m:=m) overlap ≤ 576/N m := by
  have t : 0<N m := by linarith [big h]
  have z := union_bound (u:=univ) (A:=overlap (m:=m)) univ (fun p i => extra i p)
    (fun _ _ ⟨i,v⟩ => ⟨i,mem_univ _,v⟩) (fun i _ => extra_bound h i)
  rw [card_univ,Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,size] at z
  push_cast at z
  refine z.trans_eq ?_
  field_simp
  ring

end
end PetalProbability.Chance
