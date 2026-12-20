import WarpSlots

namespace HardPetal.Warp
open AmbientTriangle Vertical Set
noncomputable section

variable {N : ℕ} (g : Loom N)
namespace Loom

/-- At a cut the two strand positions are normalized to 0 and 2,
in their actual order. Coordinates retain their original orientation. -/
def lane (a b : ℝ) : ℝ := if a<b then 0 else 2

def here (i : ℕ) := lane (g.c i) (g.c (i+1))
def other (i : ℕ) := lane (g.c (i+1)) (g.c i)

def positions (i : ℕ) (x u : ℝ) :=
  x=g.c i ∧ u=g.here i ∨ x=g.c (i+1) ∧ u=g.other i

theorem separation {i : ℕ} (h : i≤N) : g.c i ≠ g.c (i+1) := by
  have := g.big
  exact g.diff (by omega) (by omega) (by omega) (by omega)

theorem ordered {i : ℕ} (h : i≤N) : (g.here i=0 ∧ g.other i=2) ∨
    (g.here i=2 ∧ g.other i=0) := by
  rcases lt_or_gt_of_ne (g.separation h) with l|l <;>
    simp [here,other,lane,l,not_lt_of_ge l.le]

theorem position_order {i : ℕ} (h : i≤N) {x u v w : ℝ}
    (a : g.positions i x u) (b : g.positions i v w) :
    (x≤v → u≤w) ∧ (x<v → u<w) := by
  have := g.separation h
  unfold positions here other lane at *
  grind

theorem starts : g.c N=g.c 0 ∧ g.c (N+1)=g.c 1 := ⟨g.back (i:=0) (by decide),g.back le_rfl⟩

theorem loop : g.positions N=g.positions 0 := by
  funext x u
  simp only [positions,here,other,g.starts.1,g.starts.2]

def slot (i : ℕ) (y : ℝ) := tick i-1≤y ∧ y≤tick i+1
def rooms (i : ℕ) (y : ℝ) := tick i-1<y ∧ y<tick i+1
def inter (N i : ℕ) (y : ℝ) := before i≤y ∧ y≤untilRow N i

theorem slots_disjoint {i j : ℕ} {y : ℝ} (u : slot i y) (v : slot j y) : i=j := by
  unfold slot at *
  rcases lt_trichotomy i j with h|h|h
  · linarith [tick_lt h]
  · exact h
  · linarith [tick_lt h]

theorem gaps_separate {i j : ℕ} (s : j≤N) (h : i<j) :
    untilRow N i < before j := by
  rw [before,ite_eq_right (by omega),untilRow,high,ite_eq_left (by omega)]
  linarith [tick_lt h]

theorem inter_disjoint {i j : ℕ} (h : i≤N) (k : j≤N) {y : ℝ}
    (u : inter N i y) (v : inter N j y) : i=j := by
  unfold inter at *
  rcases lt_trichotomy i j with e|e|e
  · linarith [gaps_separate k e]
  · exact e
  · linarith [gaps_separate h e]

theorem separate {i j : ℕ} (h : i<N) (k : j≤N) {y : ℝ}
    (u : rooms i y) (v : inter N j y) : False := by
  unfold rooms inter at *
  rcases lt_trichotomy i j with e|e|e
  · rw [before,ite_eq_right (by omega)] at v
    linarith [tick_lt e]
  · subst j
    rw [untilRow,high,ite_eq_left h] at v
    linarith
  · linarith [(slot_next k).2,tick_lt e]

def phase (t y : ℝ) := max 0 (min 1 (y-t+1/2))

def above (y x v : ℝ) :=
  ∃ i<N, slot i y ∧ x=blend (phase (tick i) y) (g.c i) (g.c (i+2)) ∧
                     v=blend (phase (tick i) y) (g.here i) (g.other (i+1))

def below (y x v : ℝ) :=
  (∃ i≤N, inter N i y ∧ g.positions i x v) ∨
  (∃ i<N, rooms i y ∧ x=g.c (i+1) ∧
      v=blend ((y-tick i+1)/2) (g.other i) (g.here (i+1)))

def sorting (y z x v : ℝ) :=
  (z<1 → g.above y x v) ∧ (z=1 → g.below y x v) ∧ (1<z → g.positions 0 x v)


theorem below_order {x v u w y : ℝ} (a : g.below y x v) (b : g.below y u w) :
    (x≤u → v≤w) ∧ (x<u → v<w) := by
  rcases a with ⟨i,h,p,l⟩|⟨i,h,p,l,m⟩ <;> rcases b with ⟨j,k,q,r⟩|⟨j,k,q,r,s⟩
  · obtain rfl := inter_disjoint h k p q
    exact g.position_order h l r
  · exact (separate k h q p).elim
  · exact (separate h k p q).elim
  · obtain rfl := slots_disjoint (show slot i y from ⟨p.1.le,p.2.le⟩)
      (show slot j y from ⟨q.1.le,q.2.le⟩)
    simp [l,r,m,s]

theorem sorting_safe : Safe g.sorting := by
  intro y z x v u w a b
  rcases lt_trichotomy z 1 with t|t|t
  · obtain ⟨i,_,e,rfl,rfl⟩ := a.1 t
    obtain ⟨j,_,f,rfl,rfl⟩ := b.1 t
    obtain rfl := slots_disjoint e f
    simp
  · exact g.below_order (a.2.1 t) (b.2.1 t)
  · exact g.position_order (Nat.zero_le _) (a.2.2 t) (b.2.2 t)

theorem enter {i : ℕ} (h : i<N) : inter N i (tick i-1) := by
  have r : untilRow N i=tick i-1 := ite_eq_left h
  rw [←r]
  exact ⟨(gap_len h.le).le,le_rfl⟩

theorem exit {i : ℕ} (h : i<N) : inter N (i+1) (tick i+1) := by
  rw [←before_next]
  exact ⟨le_rfl,(gap_len (Nat.succ_le_of_lt h)).le⟩

theorem cut {x v : ℝ} (e : g.positions 0 x v) :
    g.below (-4) x v ∧ g.below (tick N) x v := by
  have a : before 0=(-4) := rfl
  have b : untilRow N N=tick N := ite_eq_right (by omega)
  refine ⟨.inl ⟨0,Nat.zero_le _,?_,e⟩,.inl ⟨N,le_rfl,?_,by rwa [g.loop]⟩⟩
  · rw [←a];exact ⟨le_rfl,(gap_len (Nat.zero_le N)).le⟩
  · rw [←b];exact ⟨(gap_len (le_refl N)).le,le_rfl⟩

end Loom

end
end HardPetal.Warp
