import TorusCycle

namespace HardPetal.Torus
open AmbientTriangle Warp Set
noncomputable section

/-- The transverse rectangle uses half the period on each of the
two routes between (2,0) and (0,0). In the grid, d=1 is the
outer level z=0. -/
def rim (t : ℝ) : Pair :=
  (2-clip 2 (t-1)+clip 2 ((t-4)/2),clip 1 t-clip 1 (t-3))

variable {t : ℝ}

theorem first (a : 0≤t) (b : t≤1) : rim t=(2,t) := by
  rw [rim,left (show t-1≤0 by linarith),left (show (t-4)/2≤0 by linarith),
    center a b,left (show t-3≤0 by linarith)]
  simp

theorem second (a : 1≤t) (b : t≤3) : rim t=(3-t,1) := by
  rw [rim,center (by linarith) (by linarith),left (show (t-4)/2≤0 by linarith),
    right zero_le_one a,left (show t-3≤0 by linarith)]
  congr 1 <;> ring

theorem third (a : 3≤t) (b : t≤4) : rim t=(0,4-t) := by
  rw [rim,right (by norm_num) (by linarith),left (show (t-4)/2≤0 by linarith),
    right zero_le_one (by linarith),center (by linarith) (by linarith)]
  congr 1 <;> ring

theorem fourth (a : 4≤t) (b : t≤8) : rim t=((t-4)/2,0) := by
  rw [rim,right (by norm_num) (by linarith),center (by linarith) (by linarith),
    right zero_le_one (by linarith),right zero_le_one (by linarith)]
  congr 1 <;> ring

theorem rim_cases (a : 0≤t) (b : t<8) :
    t≤1 ∧ rim t=(2,t) ∨ 1≤t ∧ t≤3 ∧ rim t=(3-t,1) ∨
    3≤t ∧ t≤4 ∧ rim t=(0,4-t) ∨ 4≤t ∧ rim t=((t-4)/2,0) := by
  rcases le_total t 1 with h|h
  · exact .inl ⟨h,first a h⟩
  rcases le_total t 3 with e|e
  · exact .inr (.inl ⟨h,e,second h e⟩)
  rcases le_total t 4 with f|f
  · exact .inr (.inr (.inl ⟨e,f,third e f⟩))
  exact .inr (.inr (.inr ⟨f,fourth f b.le⟩))

def meridian : Cycle 8 where
  eval := rim
  cont := by unfold rim clip;fun_prop
  loop := by norm_num [rim,clip]
  simple s t a b c d e := by
    have p := rim_cases a b
    have q := rim_cases c d
    grind

instance meridian_period : Fact (0<(8:ℝ)) := ⟨by norm_num⟩
abbrev Mer := AddCircle (8:ℝ)
def around := meridian.draw

def rectangle (v : Pair) := 0≤v.1 ∧ v.1≤2 ∧ 0≤v.2 ∧ v.2≤1
def boundary (v : Pair) := rectangle v ∧ (v.1=0 ∨ v.1=2 ∨ v.2=0 ∨ v.2=1)

theorem in_rim (z : Mer) : boundary (around z) := by
  obtain ⟨t,h,k,rfl⟩ := Cycle.special z
  rw [around,meridian.mark h k.le]
  change boundary (rim t)
  have e := rim_cases h k
  unfold boundary rectangle
  grind

theorem range_rim (p : Pair) (m : boundary p) : ∃ z, around z=p := by
  obtain ⟨x,d⟩ := p
  obtain ⟨⟨a,b,c,g⟩,e⟩ := m
  dsimp only at a b c g e
  rcases e with rfl|rfl|rfl|rfl
  · refine ⟨↑(4-d),?_⟩
    rw [around,meridian.mark (by linarith) (by linarith)]
    change rim _=_
    rw [third (by linarith) (by linarith)]; congr 1;ring
  · exact ⟨↑d,(meridian.mark c (by linarith)).trans (first c g)⟩
  · refine ⟨↑(2*x+4),?_⟩
    rw [around,meridian.mark (by linarith) (by linarith)]
    change rim _=_
    rw [fourth (by linarith) (by linarith)];congr 1;ring
  · refine ⟨↑(3-x),?_⟩
    rw [around,meridian.mark (by linarith) (by linarith)]
    change rim _=_
    rw [second (by linarith) (by linarith)];congr 1;ring

end
end HardPetal.Torus
