namespace HardPetal.Omega

/-- The closing edge is directed from the final entry to entry zero. -/
def wordEdge (N : Nat) (height : Nat → Nat) (j : Nat) : Nat × Nat :=
  (height j, height (if j+1 = N then 0 else j+1))

/-- Positive cyclic adjacency for heights taken in `[0,N)`. -/
def Suc (N a b : Nat) : Prop :=
  a + 1 = b ∨ (a + 1 = N ∧ b = 0)

/-- Opposite unit shifts on the two heights of an unordered edge. -/
def Candidate (N : Nat) (e f : Nat × Nat) : Prop :=
  (Suc N e.1 f.1 ∧ Suc N f.2 e.2) ∨
  (Suc N f.1 e.1 ∧ Suc N e.2 f.2) ∨
  (Suc N e.1 f.2 ∧ Suc N f.1 e.2) ∨
  (Suc N f.2 e.1 ∧ Suc N e.2 f.1)

/-- The five index rows for N = 4k + 1. In the two band rows u = 2i + 1. -/
def PlusRow (k u v : Nat) : Prop :=
  (u = 2*k - 3 ∧ v = 4*k - 3) ∨
  (u = 2*k - 5 ∧ v = 4*k - 6) ∨
  (u % 2 = 1 ∧ 1 ≤ u ∧ u + 7 ≤ 2*k ∧ v = 2*k + u - 1) ∨
  (u % 2 = 1 ∧ 1 ≤ u ∧ u + 9 ≤ 2*k ∧ v = 2*k + u + 1) ∨
  (4 ≤ k ∧ u = 2*k ∧ v = 4*k)

/-- The three index rows for N = 4k - 1. In the two band rows u = 2i + 2. -/
def MinusRow (k u v : Nat) : Prop :=
  (u = 2*k - 3 ∧ v = 2*k + 3) ∨
  (u % 2 = 0 ∧ 2 ≤ u ∧ u + 6 ≤ 2*k ∧ v = 2*k + 4 + u) ∨
  (u % 2 = 0 ∧ 4 ≤ u ∧ u + 6 ≤ 2*k ∧ v = 2*k + 2 + u)

/-- All listed pairs have disjoint index edges, including across the cyclic cut. -/
theorem PlusRow.separated {k u v : Nat} (hk : 3 ≤ k) (h : PlusRow k u v) :
    0 < u ∧ u + 1 < v ∧ v < 4*k+1 := by
  unfold PlusRow at h
  omega

theorem MinusRow.separated {k u v : Nat} (hk : 5 ≤ k) (h : MinusRow k u v) :
    0 < u ∧ u + 1 < v ∧ v < 4*k-1 := by
  unfold MinusRow at h
  omega

end HardPetal.Omega
