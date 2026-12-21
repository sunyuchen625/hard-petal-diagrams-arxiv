import TrailFirst
import SpaceChirality

namespace HardPetal.Trail
open MedJM Shield PetalDescent
variable {p q r u v : Word} {N B k : ℕ}

open Space Petal
variable {w : Word}

/-- The maximum along the given path is itself a witnessed size.
In particular the bound in a reachability predicate need not have
been chosen tightly beforehand. -/
theorem Path.attained (t : Path p q) :
    t.peak=p.length ∨ ∃ x∈t.steps, x.2=t.peak := by
  induction t with
  | stop => exact .inl rfl
  | @step p q r a h t ih =>
    rw [Path.peak]
    by_cases g : t.peak≤p.length
    · exact Or.inl (max_eq_left g)
    rw [max_eq_right (Nat.le_of_not_ge g)]
    rcases ih with j|⟨x,e,l⟩
    · cases a
      · exact .inl (j.trans (cyclicEq_length h).symm)
      all_goals exact .inr ⟨_,List.mem_cons_self,j.symm⟩
    right
    exact ⟨x,by cases a <;> simp [steps,e],l⟩

/-- Literal minimum of the maxima over actual paths, with no
preselected endpoint. -/
theorem minimum (h : ReducibleToMinimum p) :
    IsLeast {i : ℕ | ∃ q, Least q ∧ ∃ t : Path p q, t.peak=i} (leastPeak p h) := by
  obtain ⟨u,k,f⟩ := (least_peak h).1
  obtain ⟨t,a⟩ := bounded_iff.mp f
  have low (q : Word) (c : Least q) (s : Path p q) : leastPeak p h≤s.peak :=
    (least_peak h).2 ⟨q,c,s.bounded⟩
  refine ⟨⟨u,k,t,le_antisymm a (low _ k t)⟩,?_⟩
  rintro i ⟨q,l,s,rfl⟩
  exact low _ l s

theorem change (t : Path p q) (v : IsPetalWord p) :
    IsPetalWord q ∧ Spherical (curve p) (curve q) :=
  ⟨t.bounded.preserves_isPetalWord v,Space.path v t.bounded⟩

theorem smaller {n : ℕ} (t : Path p q) (a : q.length<n) :
    ∃ r, ∃ z : Path p r, r.length<n ∧ z.peak≤t.peak ∧ z.inserts≤t.inserts ∧
      ∀ x∈z.steps.dropLast, n≤x.2 := by
  induction t with
  | stop p => exact ⟨_,.stop p,a,le_rfl,le_rfl,by simp [Path.steps]⟩
  | @step p q r e h t ih =>
    by_cases l : q.length<n
    · refine ⟨_,.step e h (.stop _),l,?_,?_,?_⟩
      · exact max_le_max le_rfl t.bounded.head_le
      · cases e <;> simp [Path.inserts,Path.steps]
      · cases e <;> simp [Path.steps]
    obtain ⟨x,u,f,d,m,i⟩ := ih a
    refine ⟨_,.step e h u,f,max_le_max le_rfl d,?_,?_⟩
    · unfold Path.inserts at m
      cases e <;> simp [Path.inserts,Path.steps,m]
    · have j (y : Op × ℕ) (b : y.2=q.length) :
          ∀ z∈(y::u.steps).dropLast,n≤z.2 := by
        cases c : u.steps with
        | nil => simp
        | cons o os =>
          rw [c] at i
          simp [b,Nat.le_of_not_gt l] at i ⊢
          exact i
      cases e
      · exact i
      all_goals exact j _ rfl

theorem stop_early (t : Path p q) (a : q.length<p.length) :
    ∃ r, ∃ z : Path p r, z.first ∧ z.peak≤t.peak ∧ z.inserts≤t.inserts := by
  obtain ⟨r,z,g,x,k,l⟩ := smaller t a
  exact ⟨r,z,⟨g,l⟩,x,k⟩

end HardPetal.Trail
