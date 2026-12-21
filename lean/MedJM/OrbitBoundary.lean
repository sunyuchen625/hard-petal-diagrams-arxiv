import OrbitGroups

namespace PetalProbability.Orbit
open Finset Chance Local Marks Series Lengths Flow HardPetal PetalumaBridge
open scoped Classical
noncomputable section
variable {m : ℕ} {S T D : Finset (H m)} {s : Panel m} {p q : P m}
variable {x y z i j a b u v : H m}
variable {o : Order m} {k t : ℕ}

def hitNear (x : H m) (p : P m) := ∃ i∈touch (halo x), edge i p
def hitEither (x y : H m) (p : P m) := hitNear x p ∨ hitNear y p

theorem hold (g : far x y) (h : 20≤m) (a : mark x p) (b : mark y p)
    (t : runs (four x y) p q) : mark x q ∧ mark y q := by
  have v : far y x := Disjoint.symm g
  rcases double.mp t with e|e|e|e <;> rw [e] <;>
    simp only [sm_mark h,kept h g,kept h v,a,b,and_self]

theorem hold_three (h : 20≤m) (a : triple x p) (t : runs (six x) p q) : triple x q := by
  rcases nested.mp t with e|e|e|e|e|e <;> rw [e] <;>
    simp only [sm_three h,lg_three h,a]

theorem hit_double (h : 20≤m) (a : clear p) (t : runs (four x y) p q)
    (b : ¬clear q) : hitEither x y q := by
  have k (i : H m) (u : i∉halo x) (v : i∉halo y) : q i=p i := by
    rcases double.mp t with e|e|e|e <;> rw [e] <;> simp only [at_A,sm_away h u,sm_away h v]
  unfold clear at b;push Not at b
  obtain ⟨i,w⟩ := b
  by_cases e : i∈touch (halo x)
  · exact .inl ⟨i,e,w⟩
  by_cases f : i∈touch (halo y)
  · exact .inr ⟨i,f,w⟩
  rw [within] at e f
  push Not at e f
  rw [edge,k i e.1 f.1,k (i+1) e.2.1 f.2.1] at w
  exact (a i w).elim

theorem hit_three (h : 20≤m) (a : clear p) (t : runs (six x) p q)
    (b : ¬clear q) : hitNear x q := by
  have k (i : H m) (u : i∉halo x) : q i=p i := by
    rcases nested.mp t with e|e|e|e|e|e <;> rw [e] <;>
      simp only [at_A,at_B,sm_away h u,lg_away h u]
  unfold clear at b;push Not at b
  obtain ⟨i,w⟩ := b
  refine ⟨i,?_,w⟩
  by_contra e
  rw [within] at e
  push Not at e
  rw [edge,k i e.1,k (i+1) e.2.1] at w
  exact a i w

theorem boundary {W : Bag m} (a : exit p) (t : runs W p p)
    (k : ∀ q, runs W p q → ¬exception q → ∀ v, Jump q v → runs W p v) :
    ∃ q, runs W p q ∧ (exception q ∨ ¬clear q) := by
  by_contra! u
  have g : Shield (runs W p) := ⟨fun _ l => (u _ l).2,fun _ l r => (u _ l).1 (.inl r),
    fun _ _ l => k _ l (u _ l).1 _⟩
  exact a.2 (g.safe t)

end
end PetalProbability.Orbit
