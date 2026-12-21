import ChanceSparse

namespace PetalProbability.Chance
open Finset
open scoped Classical
noncomputable section
variable {m : ℕ}

variable {s : Panel m} {S T : Finset (H m)} {a b : Flag m} {p : P m}

theorem union_bound {α β : Type} {u : Finset α} (v : Finset β) (F : α → β → Prop)
    {A : α → Prop} (g : ∀ p ∈ u, A p → ∃ i ∈ v, F p i)
    {z : ℝ} (b : ∀ i ∈ v, avg u (fun p => bit (F p i)) ≤ z) :
    avg u (fun p => bit (A p)) ≤ v.card*z := by
  calc
    _ ≤ avg u (fun p => ∑ i ∈ v, bit (F p i)) := by
      apply mono
      intro p h
      by_cases e : A p
      · obtain ⟨i,k,t⟩ := g p h e
        rw [yes e,←yes t]
        exact single_le_sum (f:=fun i => bit (F p i)) (fun _ _ => nn _) k
      rw [no e]
      exact sum_nonneg fun _ _ => nn _
    _ ≤ _ := by
      rw [sums,←nsmul_eq_mul,←sum_const]
      exact sum_le_sum b

def crowd (S : Finset (H m)) : Finset (Flag m) := univ.filter fun a =>
  ¬Disjoint (supp a) S

theorem crowd_card (d : S.card≤3) : (crowd S).card ≤ 18 := by
  let I (x : H m) := (univ : Finset Bool) ×ˢ ({x,x-1,x-1-1} : Finset (H m))
  have z : crowd S ⊆ S.biUnion I := by
    intro a h
    obtain ⟨x,g,t⟩ := not_disjoint_iff.mp (mem_filter.mp h).2
    refine mem_biUnion.mpr ⟨x,t,mem_product.mpr ⟨mem_univ _,?_⟩⟩
    simp only [supp,mem_insert,mem_singleton] at g
    rcases g with rfl | rfl | rfl <;> simp
  calc
    _ ≤ _ := card_le_card z
    _ ≤ ∑ x ∈ S, (I x).card := card_biUnion_le
    _ ≤ ∑ _ ∈ S, 6 := by
      refine sum_le_sum fun x _ => ?_
      rw [show (I x).card=_ from card_product ..,card_univ,Fintype.card_bool]
      exact Nat.mul_le_mul_left 2 card_le_three
    _ ≤ 18 := by simp;omega

def brush (a : Flag m) (T : Finset (H m)) (p : P m) :=
  ∃ x ∈ supp a, ∃ y ∈ T, p x=y ∧ event a p
def dirt (S T : Finset (H m)) (p : P m) :=
  ∃ a, Disjoint (supp a) S ∧ brush a T p

theorem dirt_bound (h : 10≤m) (g : Free s S) (d : S.card≤3) (e : T.card≤3) :
    avg s (fun p => bit (dirt S T p)) ≤ 144/N m := by
  have z : 0<N m := by linarith [big h]
  have v (a : Flag m) (f : Disjoint (supp a) S) :
      avg s (fun p => bit (brush a T p)) ≤ 72/(N m)^2 := by
    have u := union_bound (u:=s) (A:=brush a T) (supp a ×ˢ T)
      (fun p t => p t.1=t.2 ∧ event a p)
      (fun p _ ⟨x,k,y,l,t⟩ => ⟨(x,y),mem_product.mpr ⟨k,l⟩,t⟩)
      (fun i k => seen h g d _ (disjoint_left.mp f (mem_product.mp k).1) a f i.2)
    refine u.trans ?_
    rw [card_product]
    have b : (((supp a).card*T.card:ℕ):ℝ) ≤ 9 := by
      exact_mod_cast Nat.mul_le_mul (supp_card a) e
    field_simp
    linarith
  have u := union_bound (u:=s) (A:=dirt S T) (univ.filter fun a => Disjoint (supp a) S)
    (fun p a => brush a T p) (fun p _ ⟨a,f,k⟩ => ⟨a,mem_filter.mpr ⟨mem_univ _,f⟩,k⟩)
    (fun a k => v a (mem_filter.mp k).2)
  refine u.trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le ..))
    (by positivity)).trans_eq ?_)
  rw [card_univ,Fintype.card_prod,Nat.cast_mul,Fintype.card_bool,size]
  push_cast
  field_simp
  ring

end
end PetalProbability.Chance
