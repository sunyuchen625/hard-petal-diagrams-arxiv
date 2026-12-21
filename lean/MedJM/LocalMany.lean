import DinnerExpansion

namespace PetalProbability.Local
open Finset Chance
open scoped Classical
noncomputable section
variable {m : ℕ} {S T D : Finset (H m)} {s : Panel m} {p q : P m}
variable {x y z i j : H m}

theorem expose_many (h : 20≤m) (g : Free s S) (d : S.card≤20) (a : x ∉ S)
    (F : P m → H m → Prop) (r : Reads S F)
    (b : ℝ) (u : 0≤b) (k : ∀ p ∈ s, ∑ i ∈ Sᶜ, bit (F p (p i)) ≤ b) :
    avg s (fun p => bit (F p (p x))) ≤ 2*b/N m := by
  have t : 45≤N m := by unfold N;exact_mod_cast (show 45≤2*m+5 by omega)
  have j : (S.card:ℝ)≤20 := by exact_mod_cast d
  have e := (expose g a (fun p i => bit (F p i))
    (fun _ _ eq => by rw [r eq])).trans_le (le_const u k)
  have v := lower (s:=s) (f:=fun p => bit (F p (p x))) (fun _ _ => nn _)
  rw [le_div_iff₀ (by linarith : 0<N m)]
  nlinarith

theorem pin_many (h : 20≤m) (g : Free s S) (d : S.card≤20) (a : x ∉ S) (y : H m) :
    avg s (fun p => bit (p x=y)) ≤ 2/N m := by
  simpa using expose_many h g d a (fun _ z => z=y) (fun _ _ _ => rfl) 1 zero_le_one
    (by
      intro p _
      calc
        _ ≤ ∑ i, bit (p i=y) := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => nn _)
        _ = ∑ i : H m, bit (i=y) := Equiv.sum_comp p (fun i => bit (i=y))
        _ = 1 := by
          rw [sum_eq_single_of_mem y (mem_univ _) (fun i _ k => no k)]
          exact yes rfl)

theorem near_many (h : 20≤m) (g : Free s S) (d : S.card≤19) (a : x ∉ S) (b : x≠y) :
    avg s (fun p => bit (near (p x) (p y))) ≤ 4/N m := by
  have u := card_insert_le y S
  suffices avg s (fun p => bit (near (p x) (p y))) ≤ 2*2/N m by norm_num at this;exact this
  refine expose_many h (grow g y) (by omega) (by simp [a,b]) (fun p z => near z (p y))
    (fun p q k => by dsimp only; rw [k y (by simp)]) 2 (by norm_num) ?_
  intro p _
  calc
    _ ≤ ∑ i, bit (near (p i) (p y)) := sum_le_sum_of_subset_of_nonneg
      (subset_univ _) (fun _ _ _ => nn _)
    _ = 2 := by
      simp_rw [near_symm _ (p y)]
      exact (Equiv.sum_comp p (fun z => bit (near (p y) z))).trans (count_near _)

theorem either (h : 20≤m) (g : Free s S) (d : S.card≤19) (b : x≠y)
    (a : x ∉ S ∨ y ∉ S) :
    avg s (fun p => bit (near (p x) (p y))) ≤ 4/N m := by
  rcases a with t|t
  · exact near_many h g d t b
  · refine le_trans (mono ?_) (near_many h g d t b.symm)
    exact fun p _ => bit_le (near_symm _ _).mp

theorem seen_many (h : 20≤m) (g : Free s S) (d : S.card≤17) (x : H m) (u : x∉S)
    (a : Flag m) (f : Disjoint (supp a) S) (y : H m) :
    avg s (fun p => bit (p x=y ∧ event a p)) ≤ 8/(N m)^2 := by
  have z : 0<N m := by linarith [big (show 10≤m by omega)]
  have r : a.2∉insert x S ∨ tip a∉insert x S := by
    have b := ends a
    simp only [mem_insert,disjoint_left.mp f b.2.1,disjoint_left.mp f b.2.2,or_false]
    by_contra! k
    exact b.1 (k.1.trans k.2.symm)
  have t := card_insert_le x S
  have gf : Free (s.filter (pin x y)) (insert x S) := by
    intro p q k
    change (p∈s.filter (pin x y))=(q∈s.filter (pin x y))
    rw [mem_filter,mem_filter,show (p∈s)=(q∈s) from g (fun i z => k i (mem_insert_of_mem z))]
    unfold pin
    rw [k x (by simp)]
  have e := either h gf (by omega) (ends a).1 r
  have k : avg s (fun p => bit (pin x y p)) ≤ 2/N m := pin_many h g (by omega) u y
  change avg s (fun p => bit (pin x y p ∧ event a p)) ≤ _
  simp only [←and_mul]
  rw [Chance.restrict]
  have l : avg (s.filter (pin x y)) (fun p => bit (event a p)) ≤ 4/N m :=
    (mono (fun _ _ => bit_le (occurs (a:=a)))).trans e
  exact (mul_le_mul k l (lower (fun _ _ => nn _)) (by positivity)).trans_eq (by ring)

end
end PetalProbability.Local
