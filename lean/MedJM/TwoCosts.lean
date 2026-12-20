import WordMinimum

namespace HardPetal.MedJM
open Omega
variable {p q : Word} {N e : ℕ}

theorem Threshold.exact (t : Threshold q p N (N+e)) (h : Minimum p) :
    Exact q p.length e := by
  apply Exact.of_min t.type h
  rw [HasExcess,t.size]
  exact t.bySize

/-- The two witnesses share the same minimum endpoint and size.
The peak tests include all moves, even for the ordinary upper paths. -/
theorem both_minimum (h : Minimum p) (b : 5*p.length+4 ≤ N) (o : N%2=1) :
    ∃ x y, x≠y ∧ Threshold x p N (N+2) ∧ OneRun (N+2) x p ∧ Exact x p.length 2 ∧
      Threshold y p N (N+4) ∧ Rigid y ∧ Exact y p.length 4 := by
  have := h.1.2.1
  obtain ⟨x,t,r,_⟩ := theorem14 h (by omega : p.length+8≤N) o
  obtain ⟨y,u,s,_⟩ := theorem15 h.1 b o
  refine ⟨x,y,?_,t,r,t.exact h,u,s,u.exact h⟩
  rintro rfl
  have := (u.target _).mp ((t.target _).mpr le_rfl)
  omega

theorem both_unknot (b : 9≤N) (o : N%2=1) :
    ∃ x y, x≠y ∧ Threshold x [0] N (N+2) ∧ OneRun (N+2) x [0] ∧ Exact x 1 2 ∧
      Threshold y [0] N (N+4) ∧ Rigid y ∧ Exact y 1 4 := by
  have h : Minimum [0] := ⟨(isPetalWordB_true_iff _).mp (by decide),fun _ a _ => a.2.1⟩
  exact both_minimum h b o

theorem best_offset {j : ℕ} (l : j<8) (k : j%2=0) :
    ¬∀ p, Minimum p → ∃ q, IsPetalWord q ∧ q.length=p.length+j ∧ Same q p ∧ Hard q := by
  intro a
  have h : Minimum [0] := ⟨(isPetalWordB_true_iff _).mp (by decide),fun _ u _ => u.2.1⟩
  have t := (hard_unknot (N:=1+j) (by omega)).mp (a [0] h)
  omega

/-- A minimal representative of a knot need only exist in the move
class. Global completeness of the move calculus is stronger than needed. -/
structure Meaning {K : Type*} (kind : Word → K) (μ : K → ℕ) : Prop where
  step : Respects kind
  lower : ∀ p, IsPetalWord p → μ (kind p) ≤ p.length
  representative : ∀ p, IsPetalWord p → ∃ q, Same p q ∧ q.length=μ (kind p)

variable {K : Type*} {kind : Word → K} {μ : K → ℕ}

theorem Meaning.size (a : Meaning kind μ) (h : Minimum p) : μ (kind p)=p.length := by
  obtain ⟨q,t,l⟩ := a.representative _ h.1
  exact le_antisymm (a.lower _ h.1) (l ▸ h.2 q ((associated t).mp h.1) t)

theorem Meaning.real (a : Meaning kind μ) (h : Exact p N e) : μ (kind p)=N ∧
    (∀ B, (∃ q, q.length=μ (kind p) ∧ ReachableBounded B p q) ↔ p.length+e≤B) := by
  obtain ⟨q,u,l,r⟩ := h.attains
  have t : μ (kind p)=N := by rw [transport a.step (path_same h.1 r),a.size u,l]
  exact ⟨t,by rw [t]; exact h.2.2⟩

end HardPetal.MedJM
#print axioms HardPetal.MedJM.both_minimum
#print axioms HardPetal.MedJM.both_unknot
#print axioms HardPetal.MedJM.best_offset
