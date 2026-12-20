import WarpBridge

namespace HardPetal.Warp
open AmbientTriangle Vertical Set
noncomputable section

/-! Work in the coordinates (grid column, four times the row, height)
of ReturnGrid. A horizontal at row i runs from c i to c (i+2). The
last two indices after the cut repeat the first two columns. -/
structure Loom (N : ℕ) where
  big : 5≤N
  c : ℕ → ℝ
  same : ∀ i j, i≤N+1 → j≤N+1 → (c i=c j ↔ i=j ∨ i+N=j ∨ j+N=i)

def tick (i : ℕ) := 4*(i:ℝ)

theorem tick_lt {a b : ℕ} (h : a<b) : tick a+4≤tick b := by
  have e : (a:ℝ)+1≤b := by exact_mod_cast Nat.succ_le_of_lt h
  unfold tick; linarith

theorem tick_mono {a b : ℕ} (h : a≤b) : tick a≤tick b := by
  unfold tick
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by norm_num)

@[simp] theorem tick_add (a b : ℕ) : tick (a+b)=tick a+tick b := by simp [tick,mul_add]
@[simp] theorem tick_zero : tick 0=0 := by simp [tick]
@[simp] theorem tick_one : tick 1=4 := by simp [tick]
@[simp] theorem tick_two : tick 2=8 := by norm_num [tick]

theorem tick_nn (a : ℕ) : 0≤tick a := by unfold tick; positivity

def bar (a b t d : ℝ) :=
  arc (a,t-d,1) (a,t-d/2,0) ∪ arc (a,t-d/2,0) (b,t+d/2,0) ∪
  arc (b,t+d/2,0) (b,t+d,1)

variable {N : ℕ} (g : Loom N)
namespace Loom

theorem diff {i j : ℕ} (a : i≤N+1) (b : j≤N+1) (e : i<j) (f : j < i+N) :
    g.c i ≠ g.c j := fun h => by have := (g.same _ _ a b).mp h; omega

theorem distinct {i : ℕ} (h : i<N) :
    g.c i ≠ g.c (i+1) ∧ g.c (i+1) ≠ g.c (i+2) ∧ g.c i ≠ g.c (i+2) := by
  have := g.big
  exact ⟨g.diff (by omega) (by omega) (by omega) (by omega),
    g.diff (by omega) (by omega) (by omega) (by omega),
    g.diff (by omega) (by omega) (by omega) (by omega)⟩

theorem back {i : ℕ} (a : i≤1) : g.c (N+i)=g.c i :=
  (g.same _ _ (by omega) (by omega)).mpr (by omega)

def low (d : ℝ) (j : ℕ) := if j<2 then (-4 : ℝ) else tick j-8+d
def high (N : ℕ) (d : ℝ) (j : ℕ) := if j<N then tick j-d else tick N

def link (d : ℝ) (j : ℕ) := rail (g.c j) 1 (low d j) (high N d j)

def front (d : ℝ) := ⋃ i∈Iio N, bar (g.c i) (g.c (i+2)) (tick i) d
def middle (d : ℝ) := ⋃ i∈Ico 2 N, g.link d i
def allRails (d : ℝ) := ⋃ i∈Iic (N+1), g.link d i
def ends := Gate.bridge (g.c 0) (-4) (tick N) ∪ Gate.bridge (g.c 1) (-4) (tick N)
def threaded (d : ℝ) := g.front d ∪ g.allRails d ∪ g.ends

def down (j : ℕ) (a : j≤1) : Gate where
  x := g.c j
  a := tick j
  b := tick (N+j-2)
  L := -4
  R := tick N
  left := by linarith [tick_nn j]
  gap := by
    have := g.big
    have e := tick_mono (show j+2≤N+j-2 by omega)
    rw [tick_add,tick_two] at e
    linarith
  right := by have := g.big; linarith [tick_lt (show N+j-2<N by omega)]

def base := g.front 0 ∪ g.middle 0
def raw := g.base ∪ (g.down 0 (by decide)).initial ∪ (g.down 1 le_rfl).initial

theorem poly_base : Poly g.base := by
  apply Poly.join
  · exact Poly.finite (Set.finite_Iio _) fun _ _ =>
      .join (.join (.line ..) (.line ..)) (.line ..)
  · exact Poly.finite (Set.finite_Ico ..) fun _ _ => .line ..

end Loom

end
end HardPetal.Warp
