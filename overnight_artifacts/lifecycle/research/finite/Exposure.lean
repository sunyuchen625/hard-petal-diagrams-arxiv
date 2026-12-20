import SizeBias

/-! Condition only on the position d. Transpositions show that a
specified free slot can be replaced by the average over all such slots. -/
namespace PetalProbability.Switch
open Finset
variable {m : ℕ} {d i : Height m} {T : Finset (Height m)}

def free (d : Height m) := (indices m).erase d

theorem off (h : d ∈ active m) : d≠0 ∧ d≠1 ∧ d≠last m := by
  simp only [active,indices,mem_erase,mem_univ] at h
  exact ⟨h.2.2.1,h.2.1,h.1⟩

theorem slots (h : d ∈ active m) :
    1 ∈ free d ∧ d+1 ∈ (free d).erase 1 ∧
    (free d).card=2*m+3 ∧ ((free d).erase 1).card=2*m+2 := by
  obtain ⟨a,b,c⟩:=off h
  have g : d+1≠0 := by rw [← last_next m]; exact fun e => c (add_right_cancel e)
  have t : d+1≠1 := fun e => a (add_right_cancel (e.trans (zero_add _).symm))
  have k : d+1≠d := fun e => (idx m).1 (add_left_cancel (e.trans (add_zero _).symm))
  have r : (1:Height m) ∈ free d :=
    mem_erase.mpr ⟨b.symm,mem_erase.mpr ⟨(idx m).1,mem_univ _⟩⟩
  have len : (free d).card=2*m+3 := by
    have hd : d ∈ indices m:=mem_erase.mpr ⟨a,mem_univ _⟩
    rw [free,card_erase_of_mem hd,indices_card]; omega
  exact ⟨r,mem_erase.mpr ⟨t,mem_erase.mpr ⟨k,mem_erase.mpr ⟨g,mem_univ _⟩⟩⟩,
    len,by rw [card_erase_of_mem r,len]; omega⟩

def exchange (i j : Height m) : Equiv.Perm (Cycle m) :=
  Equiv.equivCongr (Equiv.swap i j).symm (Equiv.refl _)

theorem exchange_apply (p : Cycle m) (i j x : Height m) :
    exchange i j p x=p (Equiv.swap i j x) := rfl

theorem exchange_fix (p : Cycle m) {i j x : Height m} (hi : i ∈ T)
    (hj : j ∈ T) (hx : x ∉ T) : exchange i j p x=p x := by
  rw [exchange_apply,Equiv.swap_apply_of_ne_of_ne
    (fun e : x=i => hx (e.symm ▸ hi)) (fun e : x=j => hx (e.symm ▸ hj))]

theorem bound (sub : T ⊆ free d) (hi : i ∈ T)
    (G : Cycle m → Height m → ℕ) (b : ℕ)
    (eq : ∀ j ∈ T, ∀ p, G (exchange i j p) i=G p j)
    (lim : ∀ p : Cycle m, ∑ j ∈ T, G p j ≤ b) :
    (T.card:ℝ)*(∑ p ∈ sector d, (G p i:ℝ)) ≤ (sector d).card * (b:ℝ) := by
  have a : (0:Height m) ∉ T := fun e => by simpa [free,indices] using sub e
  have k : d ∉ T := fun e => by simpa [free] using sub e
  have reindex (j) (hj : j ∈ T) :
      (∑ p ∈ sector d, G p j) = ∑ p ∈ sector d, G p i := by
    apply sum_equiv (exchange i j)
    · intro p
      rw [in_sector,in_sector,exchange_fix p hi hj a,exchange_fix p hi hj k]
    · exact fun p _ => (eq j hj p).symm
  have u : T.card*(∑ p ∈ sector d, G p i) ≤ (sector d).card*b := by
    calc
      _ = ∑ _ ∈ T, ∑ p ∈ sector d, G p i := by simp
      _ = ∑ j ∈ T, ∑ p ∈ sector d, G p j := by
        exact sum_congr rfl fun j hj => (reindex j hj).symm
      _ ≤ _ := by
        rw [sum_comm]
        simpa using sum_le_card_nsmul (sector d) (fun p => ∑ j ∈ T, G p j) b (fun p _ => lim p)
  exact_mod_cast u

theorem to_label (T : Finset (Height m)) (p : Cycle m) (x : Height m) :
    (∑ j ∈ T, up (p j) x) ≤ 1 := by
  unfold up
  rw [← card_filter]
  refine card_le_one.mpr ?_
  intro i a j b
  exact p.injective (add_right_cancel (((mem_filter.mp a).2).symm.trans (mem_filter.mp b).2))

theorem from_label (T : Finset (Height m)) (p : Cycle m) (x : Height m) :
    (∑ j ∈ T, up x (p j)) ≤ 1 := by
  unfold up
  rw [← card_filter]
  refine card_le_one.mpr ?_
  intro i a j b
  exact p.injective (((mem_filter.mp a).2).trans (mem_filter.mp b).2.symm)

end PetalProbability.Switch
#print axioms PetalProbability.Switch.bound
