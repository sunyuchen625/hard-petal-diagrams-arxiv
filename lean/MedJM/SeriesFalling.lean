import SeriesTotals

namespace PetalProbability.Series
open Finset Chance Local Marks
open scoped Classical
noncomputable section
variable {m : ℕ} {S T D : Finset (H m)} {s : Panel m} {p q : P m}
variable {x y z i j a b u v : H m}

section
variable {α : Type} [DecidableEq α]

def falling (S : Finset α) := ∑ i∈S, ∑ j∈S.erase i, (((S.erase i).erase j).card:ℝ)
def second (S : Finset α) := ∑ i∈S, ((S.erase i).card:ℝ)
theorem falling_nn (S : Finset α) : 0≤falling S := sum_nonneg fun _ _ =>
  sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem card_second (S : Finset α) : second S=S.card*((S.card:ℝ)-1) := by
  have u (i) (k : i∈S) : ((S.erase i).card:ℝ)=(S.card:ℝ)-1 := by
    rw [card_erase_of_mem k,Nat.cast_sub (card_pos.mpr ⟨_,k⟩),Nat.cast_one]
  rw [second,sum_congr rfl u,sum_const,nsmul_eq_mul]

theorem card_falling (S : Finset α) : falling S=S.card*((S.card:ℝ)-1)*((S.card:ℝ)-2) := by
  have k (i) (u : i∈S) : second (S.erase i)=((S.card:ℝ)-1)*((S.card:ℝ)-2) := by
    rw [card_second,card_erase_of_mem u,Nat.cast_sub (card_pos.mpr ⟨_,u⟩),Nat.cast_one];ring
  change (∑ i∈S, second (S.erase i))=_
  rw [sum_congr rfl k,sum_const,nsmul_eq_mul,mul_assoc]

theorem falling_large {S : Finset α} (h : 3≤S.card) :
    (S.card:ℝ)≤falling S ∧ second S≤falling S ∧ 1≤falling S := by
  have k : 3≤(S.card:ℝ) := by exact_mod_cast h
  rw [card_falling,card_second]
  have b : (S.card:ℝ)≤S.card*((S.card:ℝ)-1) := by nlinarith
  have a : S.card*((S.card:ℝ)-1) ≤ S.card*((S.card:ℝ)-1)*((S.card:ℝ)-2) :=
    le_mul_of_one_le_right (by linarith) (by linarith)
  exact ⟨b.trans a,a,by linarith⟩

theorem small_card (S : Finset α) :
    |bit S.Nonempty-(S.card:ℝ)+second S/2| ≤ 3*falling S := by
  rcases lt_or_ge S.card 3 with u|u
  · rw [card_second,card_falling,←card_pos]
    rcases (show S.card=0 ∨ S.card=1 ∨ S.card=2 by omega) with k|k|k <;> rw [k] <;>
      norm_num [bit]
  obtain ⟨l,t,w⟩ := falling_large u
  have y : 0≤second S := sum_nonneg fun _ _ => Nat.cast_nonneg _
  rw [abs_le];constructor <;> linarith [nn S.Nonempty,small S.Nonempty,Nat.cast_nonneg (α:=ℝ) S.card]

variable [Fintype α]

theorem spread (S : Finset α) (F : α → ℝ) :
    (∑ i∈S, F i) = ∑ i, bit (i∈S)*F i := by
  simp [bit,ite_mul]

theorem as_sum (S : Finset α) : (S.card:ℝ)=∑ i, bit (i∈S) := by
  simpa using spread S (fun _ => 1)

theorem falling_eq (S : Finset α) :
    falling S = ∑ i, ∑ j, ∑ k, bit (i∈S ∧ j∈S.erase i ∧ k∈(S.erase i).erase j) := by
  unfold falling
  rw [spread]
  apply sum_congr rfl
  intro i _
  rw [spread,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [as_sum,mul_sum,mul_sum]
  simp only [and_mul]
end

end
end PetalProbability.Series
