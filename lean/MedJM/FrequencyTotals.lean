import FrequencyAccounts
import FrequencyCaps

namespace PetalProbability.Frequency
open Finset Chance Dinner Events PetalumaBridge
open scoped Classical
noncomputable section
variable {m : ℕ}


theorem split_count {P Q : Sample m → Prop} (a : ∀ p, Q p → P p) :
    count P=count Q+count (fun p => P p ∧ ¬Q p) := by
  let chosen := fun F : Sample m → Prop => univ.filter F
  have h : chosen Q ⊆ chosen P := fun _ v =>
    mem_filter.mpr ⟨mem_univ _,a _ (mem_filter.mp v).2⟩
  have k : chosen (fun p => P p ∧ ¬Q p) = chosen P \ chosen Q := by
    ext;simp [chosen]
  change (chosen P).card=(chosen Q).card+(chosen (fun p => P p ∧ ¬Q p)).card
  rw [k,card_sdiff_of_subset h]
  exact (Nat.add_sub_of_le (card_le_card h)).symm

def Result (m a x r d c : ℕ) :=
  count (m:=m) A=a ∧ count (m:=m) (fun p => A p ∧ B p)=x ∧
  count (m:=m) R=r ∧ count (m:=m) D=d ∧ count (m:=m) C=c

theorem totals {a b c d : ℕ} (k : bound m=↑(a+b+c+d))
    (t : a≤count (m:=m) C)
    (u : b≤count (m:=m) (fun p => R p ∧ ¬C p))
    (v : c≤count (m:=m) (fun p => D p ∧ ¬R p))
    (w : d≤count (m:=m) (fun p => A p ∧ ¬D p)) :
    Result m (a+b+c+d) (c+d) (a+b) (a+b+c) a := by
  have r := split_count (P:=R (m:=m)) (Q:=C) (fun _ => c_r)
  have s := split_count (P:=D (m:=m)) (Q:=R) (fun _ => r_d)
  have z := split_count (P:=A (m:=m)) (Q:=D) (fun _ => d_a)
  have y := split_count (P:=A (m:=m)) (Q:=R) (fun _ q => d_a (r_d q))
  have e : (fun p : Sample m => A p ∧ ¬R p)=(fun p => A p ∧ B p) := by
    funext p
    rw [r_iff];apply propext;tauto
  rw [e] at y
  have x := upper m
  rw [k] at x
  unfold Result
  omega

end
end PetalProbability.Frequency
