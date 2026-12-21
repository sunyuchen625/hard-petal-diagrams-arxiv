import CoverEvent

namespace PetalProbability.Events
open HardPetal Chords Block Omega MedJM PetalumaBridge Finset
open scoped Classical
noncomputable section
variable {m : ℕ}

def prob (P : Sample m → Prop) : ℝ :=
  ((univ.filter P).card : ℝ) / Fintype.card (Sample m)

theorem prob_le {P Q : Sample m → Prop} (sub : ∀ p, P p → Q p) : prob P ≤ prob Q :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card
    (fun x h => mem_filter.mpr ⟨mem_univ _,sub x (mem_filter.mp h).2⟩))) (by positivity)

theorem prob_congr {P Q : Sample m → Prop} (h : ∀ p, P p ↔ Q p) : prob P = prob Q := by
  rw [show P=Q by funext p; exact propext (h p)]

theorem prob_diff {P Q : Sample m → Prop} (sub : ∀ p, Q p → P p) :
    prob (fun x => P x ∧ ¬Q x) = prob P - prob Q := by
  have e : (univ.filter fun x => P x ∧ ¬Q x) = univ.filter P \ univ.filter Q := by
    ext x
    simp
  have j : univ.filter Q ⊆ univ.filter P := fun x h => mem_filter.mpr ⟨mem_univ _,sub x (mem_filter.mp h).2⟩
  unfold prob
  rw [←sub_div,←Nat.cast_sub (card_le_card j),←card_sdiff_of_subset j,←e]
  congr 3
  ext
  simp

def avoid (m : ℕ) := prob (m:=m) A
def rigid (m : ℕ) := prob (m:=m) R
def stable (m : ℕ) := prob (m:=m) D
def locked (m : ℕ) := prob (m:=m) C
def loss (m : ℕ) := prob (m:=m) fun p => A p ∧ B p
def exits (m : ℕ) := prob (m:=m) fun p => A p ∧ ¬D p
def few (m : ℕ) := prob (m:=m) fun p => A p ∧ H p

theorem loss_eq (m : ℕ) : loss m = avoid m - rigid m := by
  unfold loss avoid rigid
  rw [←prob_diff (fun _ r => d_a (r_d r))]
  apply prob_congr
  intro p
  rw [r_iff]
  tauto

theorem exits_eq (m : ℕ) : exits m = avoid m - stable m :=
  prob_diff fun _ => d_a

theorem chain (m : ℕ) :
    locked m ≤ rigid m ∧ rigid m ≤ stable m ∧ stable m ≤ avoid m :=
  ⟨prob_le fun _ => c_r,prob_le fun _ => r_d,prob_le fun _ => d_a⟩

theorem condition (m : ℕ) :
    prob (m:=m) (fun p => D p ∧ H p) / prob (m:=m) D = few m / stable m := by
  unfold few stable
  congr 1
  exact prob_congr fun _ => ⟨fun ⟨d,h⟩ => ⟨d_a d,h⟩,fun ⟨a,h⟩ => ⟨(h_iff h).mpr a,h⟩⟩

theorem finite {m : ℕ} (h : 2≤m) :
    let N : ℝ := 2*m+5
    loss m ≤ 3/8*(N*(N+2)/((N-2)*(N-4)*(N-6))) ∧
    |avoid m - Real.exp (-2)|≤9/(4*N) ∧ |rigid m - Real.exp (-2)|≤3/N ∧
    |stable m - Real.exp (-2)|≤3/N := by
  intro n
  obtain ⟨l,e,_,a,r⟩ := theorem51_finite h
  change |avoid m-Real.exp (-2)| ≤ 9/(4*n) at a
  change |rigid m-Real.exp (-2)| ≤ 3/n at r
  refine ⟨?_,a,r,?_⟩
  · rw [loss_eq]
    rw [l] at e
    exact e
  · have t : 9/(4*n) ≤ 3/n := by
      have : 0<n := by unfold n; positivity
      field_simp
      norm_num
    have ⟨_,j,k⟩ := chain m
    rw [abs_le] at r a ⊢
    constructor <;> linarith

end
end PetalProbability.Events
