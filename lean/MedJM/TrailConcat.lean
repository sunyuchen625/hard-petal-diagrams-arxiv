import TrailTargets

namespace HardPetal.Trail
open MedJM Shield PetalDescent
variable {p q r u v : Word} {N B k : ℕ}

/-- The endpoint of the first path is the starting word of the second.
Re-cutting remains free, even at the junction. -/
def Path.join : {a b : Word} → Path a b → Path b r → Path a r
  | _,_,.stop _,t => t
  | _,_,.step e h s,t => .step e h (s.join t)

theorem Path.join_peak (s : Path p q) (t : Path q r) :
    (s.join t).peak=max s.peak t.peak := by
  induction s with
  | stop => exact (max_eq_right t.bounded.head_le).symm
  | step e h s ih => simp only [join,peak,ih,max_assoc]

theorem Path.join_steps (s : Path p q) (t : Path q r) :
    (s.join t).steps=s.steps++t.steps := by
  induction s with
  | stop => rfl
  | step e h s ih => cases e <;> simp [join,steps,ih]

theorem Path.join_ordinary (s : Path p q) (t : Path q r) :
    (s.join t).ordinary ↔ s.ordinary ∧ t.ordinary := by
  simp [ordinary,join_steps,or_imp,forall_and]

theorem Path.join_inserts (s : Path p q) (t : Path q r) :
    (s.join t).inserts=s.inserts+t.inserts := by
  simp [inserts,join_steps]

theorem Path.split_below (t : Path p q) (a : q.length<N) :
    ∃ r, ∃ s : Path p r, ∃ z : Path r q, t=s.join z ∧ r.length<N ∧
      ∀ x∈s.steps.dropLast, N≤x.2 := by
  induction t with
  | stop p => exact ⟨_,.stop p,.stop p,rfl,a,by simp [steps]⟩
  | @step p q r e h t ih =>
    by_cases l : q.length<N
    · exact ⟨q,.step e h (.stop _),t,rfl,l,by cases e <;> simp [steps]⟩
    obtain ⟨x,u,v,f,d,i⟩ := ih a
    subst t
    refine ⟨_,.step e h u,v,rfl,d,?_⟩
    have j (y : Op × ℕ) (b : y.2=q.length) :
        ∀ z∈(y::u.steps).dropLast,N≤z.2 := by
      cases c : u.steps with
      | nil => simp
      | cons o os =>
        rw [c] at i
        simp [b,Nat.le_of_not_gt l] at i ⊢
        exact i
    cases e
    · exact i
    all_goals exact j _ rfl

theorem Path.split_first (t : Path p q) (a : q.length<p.length) :
    ∃ r, ∃ s : Path p r, ∃ z : Path r q, t=s.join z ∧ s.first := by
  obtain ⟨r,s,z,g,h⟩ := t.split_below a
  exact ⟨_,s,z,g,h⟩
end HardPetal.Trail
