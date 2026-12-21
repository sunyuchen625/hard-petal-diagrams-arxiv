import TorusMeridian

namespace HardPetal.Torus
open AmbientTriangle Warp Set
noncomputable section

/-- Counterclockwise rectangular longitude in the y,z-plane.
The flat side y∈[-4,4q] carries the braid. -/
def len (q : ℕ) := tick q+4
def period (q : ℕ) := 2*len q+2

variable {q : ℕ} {s : ℝ}

theorem length (q : ℕ) : 4≤len q := by unfold len;linarith [tick_nn q]

instance long_period (q : ℕ) : Fact (0<period q) :=
  ⟨by unfold period;linarith [length q]⟩

def edge (q : ℕ) (s : ℝ) : Pair :=
  (-4+clip (len q) s-clip (len q) (s-len q-1),
    1+clip 1 (s-len q)-clip 1 (s-2*len q-1))

theorem front (h : 0≤s) (a : s≤len q) : edge q s=(s-4,1) := by
  have := length q
  rw [edge,center h a,left (show s-len q-1≤0 by linarith),
    left (show s-len q≤0 by linarith),left (show s-2*len q-1≤0 by linarith)]
  congr 1 <;> ring

theorem rise (h : len q≤s) (a : s≤len q+1) :
    edge q s=(len q-4,1+(s-len q)) := by
  have := length q
  rw [edge,right (by linarith) h,left (show s-len q-1≤0 by linarith),
    center (by linarith) (by linarith),left (show s-2*len q-1≤0 by linarith)]
  congr 1 <;> ring

theorem rear (h : len q+1≤s) (a : s≤2*len q+1) :
    edge q s=(2*len q-3-s,2) := by
  have := length q
  rw [edge,right (by linarith) (by linarith),center (by linarith) (by linarith),
    right zero_le_one (by linarith),left (show s-2*len q-1≤0 by linarith)]
  congr 1 <;> ring

theorem fall (h : 2*len q+1≤s) (a : s≤period q) :
    edge q s=(-4,period q+1-s) := by
  have := length q
  unfold period at a ⊢
  rw [edge,right (by linarith) (by linarith),right (by linarith) (by linarith),
    right zero_le_one (by linarith),center (by linarith) (by linarith)]
  congr 1 <;> ring

theorem edge_cases (h : 0≤s) (a : s<period q) :
    s≤len q ∧ edge q s=(s-4,1) ∨
    len q≤s ∧ s≤len q+1 ∧ edge q s=(len q-4,1+(s-len q)) ∨
    len q+1≤s ∧ s≤2*len q+1 ∧ edge q s=(2*len q-3-s,2) ∨
    2*len q+1≤s ∧ edge q s=(-4,period q+1-s) := by
  rcases le_total s (len q) with t|t
  · exact .inl ⟨t,front h t⟩
  rcases le_total s (len q+1) with e|e
  · exact .inr (.inl ⟨t,e,rise t e⟩)
  rcases le_total s (2*len q+1) with f|f
  · exact .inr (.inr (.inl ⟨e,f,rear e f⟩))
  exact .inr (.inr (.inr ⟨f,fall f a.le⟩))

def longitude (q : ℕ) : Cycle (period q) where
  eval := edge q
  cont := by unfold edge clip; fun_prop
  loop := by
    have := length q
    rw [front le_rfl (by linarith),fall (by unfold period;linarith) le_rfl]
    congr 1 <;> ring
  simple s t a b c d e := by
    have u := edge_cases a b
    have v := edge_cases c d
    have := length q
    unfold period at u v b d
    grind

abbrev Lon (q : ℕ) := AddCircle (period q)

def fence (q : ℕ) (p : Pair) := -4≤p.1 ∧ p.1≤tick q ∧ 1≤p.2 ∧ p.2≤2 ∧
    (p.1= -4 ∨ p.1=tick q ∨ p.2=1 ∨ p.2=2)

theorem on_fence (x : Lon q) : fence q ((longitude q).draw x) := by
  obtain ⟨t,h,k,rfl⟩ := Cycle.special x
  rw [Cycle.mark _ h k.le]
  change fence q (edge q t)
  have a := edge_cases h k
  have := length q
  have e : len q=tick q+4 := rfl
  unfold period at k a
  unfold fence
  grind

end
end HardPetal.Torus
