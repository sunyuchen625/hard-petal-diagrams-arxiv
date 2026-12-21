import TrailPath

namespace HardPetal.Trail
open MedJM Shield PetalDescent
variable {p q r u v : Word} {N B k : ℕ}

def height (xs : List (Op × ℕ)) := (xs.map Prod.snd).foldr max 0

theorem Path.maximum (t : Path p q) : t.peak=max p.length (height t.steps) := by
  induction t with
  | stop => simp [peak,steps,height]
  | @step p q r e h t ih =>
    rw [peak,ih]
    cases e
    · rw [steps,cyclicEq_length h];omega
    all_goals rfl

theorem Path.ceiling (t : Path p q) : t.peak ≤ p.length + 2*t.inserts := by
  induction t with
  | stop => simp [peak]
  | @step p q r e h t ih =>
    rw [peak]
    refine max_le (by omega) ?_
    by_cases a : e=.add
    · subst e
      have u : q.length=p.length+2 := by
        obtain ⟨_,_,_,j,_,rfl⟩ := h
        exact tPlusAt_length _ _ _ _ j
      have d : (Path.step .add h t).inserts=t.inserts+1 := by
        simp [inserts,steps]
      omega
    have u : q.length≤p.length := by
      have r := down h a
      clear ih t h
      induction r with
      | refl => exact le_rfl
      | step _ l _ j => exact j.trans l
    have d : (Path.step e h t).inserts=t.inserts := by
      cases e <;> simp_all [inserts,steps]
    omega

theorem pad {k : ℕ} (a : ReachableNonincreasing p q) (g : p.length≤B)
    (h : ∃ t : Path q r, t.peak≤B ∧ t.inserts=k) :
    ∃ t : Path p r, t.peak≤B ∧ t.inserts=k := by
  induction a with
  | refl => exact h
  | step e l _ ih =>
    obtain ⟨t,u,o⟩ := ih (l.trans g) h
    have v := max_le g u
    cases e with
    | cyclic c => exact ⟨.step .cut c t,v,o⟩
    | rot => exact ⟨.step .turn rfl t,v,by simpa [Path.inserts,Path.steps] using o⟩
    | sym => exact ⟨.step .reflect rfl t,v,by simpa [Path.inserts,Path.steps] using o⟩
    | tMinus d =>
      exact ⟨.step .drop ⟨_,_,cyclicEq_refl _,d,cyclicEq_refl _⟩ t,v,
        by simpa [Path.inserts,Path.steps] using o⟩
    | xMove x => exact ⟨.step .exchange x t,v,by simpa [Path.inserts,Path.steps] using o⟩
    | tPlus a => exact ((not_lt_of_ge l) ((StepM.tPlus a).increases_iff_tPlus.mpr a)).elim

theorem end_le (a : ReachableNonincreasing p q) (h : p.length≤B) : q.length≤B := by
  induction a with
  | refl => exact h
  | step _ e _ k => exact k (e.trans h)

theorem counted_iff :
    ReachableWithInsertions B k p q ↔ ∃ t : Path p q, t.peak≤B ∧ t.inserts=k := by
  refine ⟨?_,fun ⟨t,u,o⟩ => o ▸ t.counted u⟩
  intro h
  induction h with
  | @finish p q g a =>
    exact pad a g ⟨.stop q,by exact (end_le a g),rfl⟩
  | insert g a e _ ih =>
    obtain ⟨t,u,o⟩ := ih
    refine pad a g ⟨.step .add e t,max_le (end_le a g) u,?_⟩
    simp [Path.inserts,Path.steps,←o]

end HardPetal.Trail
