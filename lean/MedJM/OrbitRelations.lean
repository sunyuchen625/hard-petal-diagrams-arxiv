import OrbitPersist

namespace PetalProbability.Orbit
open Finset Chance Local Marks Series Lengths Flow HardPetal PetalumaBridge
open scoped Classical
noncomputable section
variable {m : ℕ} {S T D : Finset (H m)} {s : Panel m} {p q : P m}
variable {x y z i j a b u v : H m}
variable {o : Order m} {k t : ℕ}

theorem sm_inside (h : 20≤m) (e : i∈halo x) : sm x i ∈ halo x := by
  by_contra k
  have g : sm x i=i := (sm x).injective (sm_away h k)
  exact k (g.symm ▸ e)

theorem commute (h : 20≤m) (g : far x y) (p : P m) :
    A x (A y p)=A y (A x p) := by
  ext i : 1
  simp only [at_A]
  by_cases k : i∈halo x
  · rw [sm_away h (disjoint_left.mp g k),sm_away h (disjoint_left.mp g (sm_inside h k))]
  by_cases v : i∈halo y
  · rw [sm_away h k,sm_away h (disjoint_right.mp g (sm_inside h v))]
  simp only [sm_away h k,sm_away h v]

/-- The two transpositions of nested pairs satisfy the three-term braid relation. -/
theorem braid (h : 20≤m) (x : H m) (p : P m) :
    B x (A x (B x p))=A x (B x (A x p)) := by
  apply Equiv.ext;intro i
  simp only [at_A,at_B]
  obtain ⟨a,b,d,f⟩ := sm_rules h x
  obtain ⟨r,s,t,w⟩ := lg_rules h x
  obtain ⟨g,_,k⟩ := sm_fixed h x
  obtain ⟨l,_,o⟩ := lg_fixed h x
  by_cases u : i=x ∨ i=x▹1 ∨ i=x▹2 ∨ i=x▹4 ∨ i=x▹5 ∨ i=x▹6
  · rcases u with e|e|e|e|e|e <;> rw [e] <;> simp only [a,b,d,f,r,s,t,w,g,k,l,o]
  push Not at u
  obtain ⟨z,z₁,z₂,z₄,z₅,z₆⟩ := u
  rw [lg_other h x z z₁ z₅ z₆,sm_other h x z₁ z₂ z₄ z₅,lg_other h x z z₁ z₅ z₆,
    sm_other h x z₁ z₂ z₄ z₅]

end
end PetalProbability.Orbit
