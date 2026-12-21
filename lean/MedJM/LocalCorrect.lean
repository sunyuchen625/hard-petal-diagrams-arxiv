import LocalResponse

namespace PetalProbability.Local
open Finset Chance
open scoped Classical
noncomputable section
variable {m : ℕ} {S T D : Finset (H m)} {s : Panel m} {p q : P m}
variable {x y z i j : H m}

def spoil (D : Finset (H m)) (p : P m) := ∃ i∈fixed D, edge i p

theorem num (D : Finset (H m)) (p : P m) : w p=block D p+
    count (active D) (fun i => edge i p) := by
  have e : fixed D ∪ active D=univ := by ext;simp [fixed,active];exact or_comm.mp (Classical.em _)
  unfold w
  rw [←e,sum_union];rfl
  exact disjoint_left.mpr fun _ a b => (mem_filter.mp a).2 (mem_filter.mp b).2

theorem diff_score (D : Finset (H m)) (p : P m) :
    score p-freeScore D p =
      (c-bit (safe D p))*bit (spoil D p)+c*(block D p-bit (spoil D p)) := by
  have f : clear p ↔ safe D p ∧ ¬spoil D p := by
    constructor
    · exact fun a => ⟨fun i _ => a i,fun ⟨i,_,b⟩ => a i b⟩
    rintro ⟨b,l⟩ i e
    exact b i (by by_contra h;exact l ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩,e⟩) e
  unfold score freeScore
  rw [f,num D]
  by_cases e : spoil D p <;> simp [e] <;> ring

theorem rate_bound (D : Finset (H m)) (p : P m) :
    bit (spoil D p)≤block D p ∧ |c*(block D p-bit (spoil D p))|≤collision D p := by
  have a := diff (fixed D) (fun i => edge i p)
  exact ⟨sub_nonneg.mp a.1,by
    unfold block spoil
    rw [abs_of_nonneg (mul_nonneg c_range.1.le a.1)]
    exact (mul_le_of_le_one_left a.1 c_range.2).trans a.2⟩

theorem spoil_reads (D : Finset (H m)) : Reads D (spoil D) := by
  intro p q a
  unfold spoil
  congr 1
  ext i
  apply and_congr_right
  intro k
  have g := (mem_filter.mp k).2
  simp only [loose,not_or,not_not] at g
  rw [edge,edge,a _ g.1,a _ g.2]

theorem correction (h : 20≤m) (d : D.card≤15) (f : Free s D) :
    |avg s score-avg s (freeScore D)| ≤ 4100/N m * avg s (block D)+avg s (collision D) := by
  have t := pos m
  let F := fun p => bit (spoil D p)*(c-bit (safe D p))
  have k : |avg s F|≤4100/N m * avg s (block D) := by
    unfold F
    rw [Chance.restrict,abs_mul,abs_of_nonneg (lower (fun _ _ => nn _)),mul_comm]
    rcases (s.filter (spoil D)).eq_empty_or_nonempty with e|e
    · rw [pr,e,card_empty,Nat.cast_zero,zero_div,mul_zero]
      exact mul_nonneg (by positivity) (lower (fun p _ => (nn _).trans (rate_bound D p).1))
    have z := f.keep (spoil_reads D)
    rw [union_idempotent] at z
    rw [Chance.sub,const e,abs_sub_comm]
    exact mul_le_mul (safe_bound h d z e) (mono (fun p _ => (rate_bound D p).1))
      (lower (fun _ _ => nn _)) (by positivity)
  rw [←Chance.sub]
  have e : (fun p => score p-freeScore D p)=(fun p =>
      F p+c*(block D p-bit (spoil D p))) := by
    ext p;rw [diff_score];unfold F;ring
  rw [e,Chance.add]
  exact (abs_add_le ..).trans (add_le_add k ((abs_avg ..).trans (mono (fun p _ => (rate_bound D p).2))))

end
end PetalProbability.Local
