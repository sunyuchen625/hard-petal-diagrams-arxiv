import LocalBounds

namespace PetalProbability.Local
open Finset Chance
open scoped Classical
noncomputable section
variable {m : ℕ} {S T D : Finset (H m)} {s : Panel m} {p q : P m}
variable {x y z i j : H m}

def edge (i : H m) (p : P m) := near (p i) (p (i+1))
def clear (p : P m) := ∀ i, ¬edge i p
def touch (D : Finset (H m)) := univ.filter fun i => ¬Disjoint (supp (U i)) D
def off (D : Finset (H m)) (p : P m) := ∀ i ∉ touch D, ¬edge i p
def w (p : P m) := ∑ i, bit (edge i p)
def c := Real.exp (-2)

theorem c_range : 0<c ∧ c≤1 := ⟨Real.exp_pos _,Real.exp_le_one_iff.mpr (by norm_num)⟩
theorem pos (m : ℕ) : 0<N m := by unfold N;positivity
theorem outside : i∉touch D ↔ Disjoint (supp (U i)) D := by simp [touch]
theorem within : i∈touch D ↔ i∈D ∨ i+1∈D ∨ i+1+1∈D := by
  simp [touch,supp];tauto
theorem bound (D : Finset (H m)) : (touch D).card ≤ 3*D.card := by
  have t : touch D ⊆ D.biUnion fun x => ({x,x-1,x-1-1} : Finset (H m)) := by
    intro i h
    rcases within.mp h with a|a|a
    · exact mem_biUnion.mpr ⟨_,a,by simp⟩
    · exact mem_biUnion.mpr ⟨_,a,by simp⟩
    exact mem_biUnion.mpr ⟨_,a,by simp⟩
  refine (card_le_card t).trans (card_biUnion_le.trans ?_)
  refine (sum_le_sum (g:=fun _ => 3) fun _ _ => card_le_three).trans_eq ?_
  simp [Nat.mul_comm]

theorem clean (p : P m) : clear p ↔ X p=0 := (count_zero p false).symm
theorem avoid (m : ℕ) : Pr (m:=m) clear=Events.avoid m := by
  rw [Dinner.avoid_eq];exact same fun p _ => congrArg bit (propext (clean p))

theorem baseline (h : 20≤m) : |Pr (m:=m) clear-c|≤3/N m := by
  rw [avoid]
  have a := (Events.finite (m:=m) (by omega)).2.1
  have v := pos m
  change |Events.avoid m-c|≤9/(4*N m) at a
  exact a.trans (by field_simp;norm_num)

theorem far_off (D : Finset (H m)) : Far D (fun p => bit (off D p)) := by
  intro p q e
  exact congrArg bit (propext ⟨fun a i b l => a i b ((e _ (outside.mp b)).mpr l),
    fun a i b l => a i b ((e _ (outside.mp b)).mp l)⟩)

theorem change {α : Type} {t : Finset α} {A B E : α → Prop}
    (g : ∀ p∈t, ¬E p → (A p ↔ B p)) :
    |avg t (fun p => bit (A p))-avg t (fun p => bit (B p))| ≤ avg t (fun p => bit (E p)) := by
  rw [←Chance.sub]
  refine (abs_avg ..).trans (mono ?_)
  intro p v
  by_cases e : E p
  · rw [yes e,abs_le]
    constructor <;> linarith [nn (A p),nn (B p),small (A p),small (B p)]
  rw [no e,propext (g _ v e),sub_self,abs_zero]

theorem separated (h : 20≤m) (d : D.card≤17) :
    |Pr (off D)-Pr (m:=m) clear|≤204/N m := by
  have v := pos m
  let E := fun p => ∃ i ∈ touch D, edge i p
  refine (change (E:=E) (fun p _ a => ⟨fun b i l => b i (fun k => a ⟨i,k,l⟩) l,
    fun b i _ => b i⟩)).trans ?_
  have b : ((touch D).card:ℝ)≤51 := by exact_mod_cast (bound D).trans (by omega : 3*D.card≤51)
  exact (union_bound (A:=E) (u:=univ) (touch D) (fun p i => edge i p) (fun _ _ a => a)
    (fun i _ => marginal (by omega) (U i))).trans
      ((mul_le_mul_of_nonneg_right b (by positivity)).trans_eq (by ring))

end
end PetalProbability.Local
