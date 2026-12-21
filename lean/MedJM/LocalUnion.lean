import LocalStrip

namespace PetalProbability.Local
open Finset Chance
open scoped Classical
noncomputable section
variable {m : ℕ} {S T D : Finset (H m)} {s : Panel m} {p q : P m}
variable {x y z i j : H m}

section
variable {α β : Type} {u : Finset α} {t : Finset β} {A B : α → Prop} {F : α → β → Prop}

def count (t : Finset β) (f : β → Prop) := ∑ i∈t, bit (f i)
def pairs (t : Finset β) (f : β → Prop) :=
  ∑ i∈t, ∑ j∈t.erase i, bit (f i ∧ f j)

theorem pairs_nn (t : Finset β) (f : β → Prop) : 0≤pairs t f :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => nn _

theorem diff (t : Finset β) (f : β → Prop) :
    0≤count t f - bit (∃ i∈t, f i) ∧ count t f - bit (∃ i∈t, f i) ≤ pairs t f := by
  by_cases e : ∃ i∈t, f i
  · rw [yes e]
    obtain ⟨i,a,b⟩ := e
    rw [count,←add_sum_erase _ _ a,yes b,add_sub_cancel_left]
    refine ⟨sum_nonneg fun _ _ => nn _,?_⟩
    refine le_trans ?_ (single_le_sum
      (f:=fun i => ∑ j∈t.erase i, bit (f i ∧ f j))
      (fun _ _ => sum_nonneg fun _ _ => nn _) a)
    exact sum_le_sum fun _ _ => bit_le (fun l => ⟨b,l⟩)
  have k : count t f=0 := sum_eq_zero (fun i a => no (fun l => e ⟨i,a,l⟩))
  rw [no e,k,sub_zero];exact ⟨le_rfl,pairs_nn ..⟩

theorem upper {v : ℝ} (b : ∀ i∈t, avg u (fun x => bit (F x i)) ≤ v) :
    avg u (fun x => count t (F x)) ≤ t.card*v := by
  unfold count
  rw [sums,←nsmul_eq_mul,←sum_const]
  exact sum_le_sum b

theorem second {v : ℝ} (k : 0≤v)
    (b : ∀ i ∈ t, ∀ j ∈ t, i≠j → avg u (fun x => bit (F x i ∧ F x j)) ≤ v) :
    avg u (fun x => pairs t (F x)) ≤ (t.card:ℝ)^2*v := by
  unfold pairs
  rw [sums,sq,mul_assoc,←nsmul_eq_mul,←sum_const]
  refine sum_le_sum fun i a => ?_
  have z := upper (t:=t.erase i) (u:=u) (F:=fun x j => F x i ∧ F x j)
    (v:=v) fun j l => b i a j (mem_erase.mp l).2 (mem_erase.mp l).1.symm
  exact z.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card (erase_subset ..))) k)

theorem bonferroni (a : ∀ x∈u, A x → B x) (e : ∀ x∈u, B x → (¬A x ↔ ∃ i∈t, F x i)) :
    |avg u (fun x => bit (A x))-avg u (fun x => bit (B x))+
      ∑ i∈t, avg u (fun x => bit (F x i)*bit (B x))| ≤
      avg u (fun x => pairs t (F x)) := by
  rw [←sums,←Chance.sub,←Chance.add]
  refine (abs_avg ..).trans (mono ?_)
  intro x v
  by_cases g : B x
  · have l : bit (A x)=1-bit (∃ i∈t, F x i) := by
      rw [←e x v g];by_cases y : A x <;> simp [y]
    simp only [l,yes g,mul_one]
    rw [show 1-bit (∃ i∈t, F x i)-1+(∑ i∈t, bit (F x i))=
      count t (F x)-bit (∃ i∈t, F x i) by unfold count;ring,abs_of_nonneg (diff ..).1]
    exact (diff ..).2
  simp only [no g,no (mt (a x v) g),mul_zero,sum_const_zero,sub_self,add_zero,abs_zero]
  exact pairs_nn ..
end

end
end PetalProbability.Local
