import StrandGate

namespace HardPetal.Strand
open AmbientTriangle Vertical Warp Set
noncomputable section
variable {N D i j k : ℕ} {A B : Set V}

/-- A cut perpendicular to the time coordinate encounters D strands.
Indices from N through N+D−1 repeat the first D columns. -/
structure Web (N D : ℕ) where
  count : 2≤D
  less : D<N
  c : ℕ → ℝ
  same : ∀ i j, i<N+D → j<N+D → (c i=c j ↔ i=j ∨ i+N=j ∨ j+N=i)

variable (g : Web N D)
namespace Web

theorem diff (a : i<N+D) (b : j<N+D) (e : i<j) (f : j < i+N) :
    g.c i ≠ g.c j := fun h => by have := (g.same _ _ a b).mp h;omega

theorem distinct (h : i<N) : g.c i ≠ g.c (i+D) := by
  have := g.count
  exact g.diff (by omega) (by omega) (by omega) (by have := g.less;omega)

theorem back (a : i<D) : g.c (N+i)=g.c i :=
  (g.same _ _ (by omega) (by omega)).mpr (by omega)

def low (D : ℕ) (d : ℝ) (j : ℕ) := if j<D then (-4 : ℝ) else tick (j-D)+d
abbrev high := Loom.high
def link (d : ℝ) (j : ℕ) := rail (g.c j) 1 (low D d j) (high N d j)
def front (d : ℝ) := ⋃ i∈Iio N, bar (g.c i) (g.c (i+D)) (tick i) d
def middle := ⋃ i∈Ico D N, g.link 0 i
def allRails (d : ℝ) := ⋃ i∈Iio (N+D), g.link d i
def ends := ⋃ i∈Iio D, Gate.bridge (g.c i) (-4) (tick N)
def threaded (d : ℝ) := g.front d ∪ g.allRails d ∪ g.ends

def start (i : ℕ) := rail (g.c i) 1 (tick i) (tick (N+i-D))
def finish (i : ℕ) := bend (g.c i) (tick i) (tick (N+i-D)) (-4) (tick N)
def part (k i : ℕ) := if i<k then g.finish i else g.start i
def base := g.front 0 ∪ g.middle
def stage (k : ℕ) := g.base ∪ ⋃ i∈Iio D, g.part k i
def raw := g.base ∪ ⋃ i∈Iio D, g.start i

theorem poly_base : Poly g.base := by
  apply Poly.join
  · exact Poly.finite (Set.finite_Iio _) fun _ _ =>
      .join (.join (.line ..) (.line ..)) (.line ..)
  exact Poly.finite (Set.finite_Ico ..) fun _ _ => .line ..

theorem poly_part (i k : ℕ) : Poly (g.part k i) := by
  rw [part]
  split
  · exact .join (.join (.line ..) (.join (.join (.line ..) (.line ..)) (.line ..))) (.line ..)
  exact .line ..

theorem clear_base (a : j<D) :
    ∀ y z, (g.c j,y,z)∈g.base → z<1 ∨ z=1 ∧ (y=tick j ∨ y=tick (N+j-D)) := by
  have big := g.less
  intro y z m
  rcases m with h|h
  · obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp h
    change i<N at hi
    rcases Loom.bar_high h with t|⟨t,rfl,k|k⟩
    · exact .inl t
    · have := (g.same _ _ (by omega) (by omega)).mp k
      exact .inr ⟨t,.inl (congrArg tick (by omega))⟩
    have := (g.same _ _ (by omega) (by omega)).mp k
    exact .inr ⟨t,.inr (congrArg tick (by omega))⟩
  obtain ⟨i,⟨l,r⟩,h⟩ := mem_iUnion₂.mp h
  exact (g.diff (by omega) (by omega) (by omega) (by omega) (Loom.in_plane h).symm).elim
end Web

end
end HardPetal.Strand
