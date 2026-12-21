import OutsideMinimum

namespace HardPetal.Petal.Fill.Outside
open AmbientTriangle Vertical Warp Set Board Roof Cut Petal.Fill.Star Topology Filter
noncomputable section
variable {n i j k : ℕ} {d : Labels} {A B C X : V} {K U D : Set V}
  {a b z r t s u : ℝ} {P Q T : Petal.Plane} {O F G : Plane}

open Space Trail
variable {p q w : Word} {N : ℕ}

/-- Realize all vertices of a given word path by actual diagrams.
At a stop one may redraw the last diagram with exactly the same word.
Each step, including this final redrawing, carries an ambient motion. -/
inductive Realizes : {p q : Word} → Path p q → Set V → Set V → Prop
  | stop {p : Word} {K D : Set V} (a : Diagram p K) (b : Diagram p D)
      (s : Iso K D) : Realizes (.stop p) K D
  | step {K S D : Set V} {p q w : Word} (e : Op) (g : Allows e p q) {t : Path q w}
      (a : Diagram p K) (b : Diagram q S) (s : Iso K S) (r : Realizes t S D) :
      Realizes (.step e g t) K D

theorem realize (t : Path p q) (a : Diagram p K) (b : Diagram q D) : Realizes t K D := by
  induction t generalizing K with
  | stop => exact .stop a b (same_word a b).1
  | @step p q w e g t ih =>
    let j : Path p q := .step e g (.stop q)
    have u := canonical (Trail.change j a.reads.valid).1
    exact .step e g a u (invariant a u j).1 (ih u b)

theorem achieves {t : Path p q} (z : Realizes t K D) :
    ∃ w S, Diagram w S ∧ w.length=t.peak ∧ Iso K S ∧ Iso S D := by
  induction z with
  | stop a _ s => exact ⟨_,_,a,rfl,(same_word a a).1,s⟩
  | @step K S D p q w e g t a b s l h =>
    obtain ⟨u,T,k,y,j,h⟩ := h
    rw [Path.peak]
    rcases le_total p.length t.peak with m|m
    · exact ⟨_,_,k,y.trans (max_eq_right m).symm,s.trans j,h⟩
    exact ⟨_,_,a,(max_eq_left m).symm,(same_word a a).1,s.trans (j.trans h)⟩

theorem minimum (a : Diagram p K) (r : ReducibleToMinimum p) :
    IsLeast {i : ℕ | ∃ q D, Diagram q D ∧ Spherical K D ∧ IsLeast (lengths K) q.length ∧
      ∃ t : Path p q, Realizes t K D ∧ t.peak=i} (p.length+excess p r) := by
  have m := actual_peak a r
  obtain ⟨q,D,g,v,h,t,b⟩ := m.1
  refine ⟨⟨q,D,g,v,h,t,realize t a g,b⟩,?_⟩
  rintro i ⟨w,U,e,k,l,t,_,f⟩
  exact m.2 ⟨w,U,e,k,l,t,f⟩

theorem doubling (a : Diagram (linearWord n) K) (g : 3≤n) :
    (∃ m∈lengths K, m<2*n+1) ∧
    (∀ i∈peaks (linearWord n) K, 2*n+3 ≤ i) ∧
    (Connection → ∃ i, IsLeast (peaks (linearWord n) K) i) := by
  rw [length_set a.reads.presented.1,peak_set a]
  exact Star.doubling a.reads g

end
end HardPetal.Petal.Fill.Outside
