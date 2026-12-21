import ChanceCouple

namespace PetalProbability.Chance
open Finset
open scoped Classical
noncomputable section
variable {m : ℕ}

variable {S : Finset (H m)} {A : P m → Prop} {F : P m → ℝ}

theorem pooling (S : Finset (H m)) (F : P m → ℝ) :
    mean (fun p => avg (pool S p) F)=mean F := by
  let key (p : P m) := fun i : ↥S => p i
  let _ : DecidableEq (↥S → H m) := Classical.typeDecidableEq _
  have e (p) : pool S p=univ.filter fun q => key q=key p := by
    ext q
    rw [inside,mem_filter]
    exact ⟨fun t => ⟨mem_univ _,funext fun i => t i.val i.property⟩,
      fun h i a => congrFun h.2 ⟨i,a⟩⟩
  simp_rw [e]
  exact partition univ key F

theorem centre (h : 10≤m) (d : S.card≤3) (l : Bdd F) (f : Far S F) (p : P m) :
    |avg (pool S p) F-mean F| ≤ 576/N m := by
  let v := avg (pool S p) F
  have e : avg univ (fun q => v-avg (pool S q) F)=v-mean F := by
    rw [sub,const univ_nonempty,←pooling S F]
    rfl
  change |v-mean F| ≤ _
  rw [←e]
  have : 0<N m := by linarith [big h]
  exact (abs_avg ..).trans (le_const (by positivity) fun q _ => agreement h d l f p q)

theorem together (h : 10≤m) (d : S.card≤3) (l : Bdd F) (f : Far S F) (a : Reads S A) :
    |mean (fun p => bit (A p)*F p)-Pr A*mean F| ≤ Pr A*(576/N m) := by
  have e : mean (fun p => bit (A p)*(avg (pool S p) F - mean F)) =
      mean (fun p => bit (A p)*F p)-Pr A*mean F := by
    have u : mean (fun p => bit (A p)*F p) = mean (fun p => bit (A p)*avg (pool S p) F) := by
      rw [←pooling S (fun p => bit (A p)*F p)]
      apply same
      intro p _
      rw [←mul]
      exact same fun q k => by rw [a (inside.mp k)]
    rw [u,mul_comm (Pr A)]
    simp only [mean,Pr,mul_sub,sub]
    rw [←mul]
    congr 1
    exact same fun p _ => mul_comm _ _
  rw [←e]
  refine (abs_avg ..).trans ?_
  rw [mul_comm (Pr A),Pr,mean,mean,←mul]
  apply mono
  intro p _
  rw [abs_mul,abs_of_nonneg (nn _),mul_comm]
  exact mul_le_mul_of_nonneg_right (centre h d l f p) (nn _)

theorem mean_nn (u : ∀ p, 0≤F p) : 0≤mean F := lower fun p _ => u p
theorem prob_nn (A : P m → Prop) : 0≤Pr A := mean_nn fun _ => nn _

theorem change_on {G : P m → ℝ} (l : Bdd F) (k : Bdd G)
    (g : ∀ p, ¬A p → F p=G p) :
    |mean F-mean G| ≤ 2*Pr A := by
  rw [mean,mean,←sub,Pr,mean,←mul]
  refine (abs_avg ..).trans (mono ?_)
  intro p _
  by_cases hp : A p
  · rw [yes hp]
    exact ((abs_sub ..).trans (add_le_add (l _) (k _))).trans_eq (by norm_num)
  rw [g p hp,no hp,sub_self,abs_zero,mul_zero]

end
end PetalProbability.Chance
