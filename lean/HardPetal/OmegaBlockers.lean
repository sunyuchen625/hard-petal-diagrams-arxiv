import HardPetal.OmegaMatching
import HardPetal.OmegaWords

namespace HardPetal.Omega

/-- The two portions of the even arc used in Table 1: between u,v or
after v before the cyclic cut. Offsets are counted in vertices. -/
def OnEvenArc (u v t : Nat) : Prop :=
  (u % 2 = v % 2 ∧ u + 2 ≤ t ∧ t + 2 ≤ v ∧ t % 2 = u % 2) ∨
  (u % 2 ≠ v % 2 ∧ v + 2 ≤ t ∧ t % 2 = v % 2)

theorem paired_of_evenArc {N b u v t : Nat} (hodd : N % 2 = 1)
    (hb : b < N) (hu : u < v) (hv : v < N) (_ht : t < N)
    (pu : Paired N b u) (pv : Paired N b v) (arc : OnEvenArc u v t) :
    Paired N b t := by
  unfold Paired at *
  unfold OnEvenArc at arc
  split at pu <;> split at pv <;> split <;> omega

def Circular (a x b : Nat) : Prop :=
  (a < x ∧ x < b) ∨ (x < b ∧ b < a) ∨ (b < a ∧ a < x)

/-- The endpoints of f lie on opposite open height intervals cut by e. -/
def Separates (e f : Nat × Nat) : Prop :=
  (Circular e.1 f.1 e.2 ∧ Circular e.2 f.2 e.1) ∨
  (Circular e.1 f.2 e.2 ∧ Circular e.2 f.1 e.1)

private theorem circular_spin {N r a x b : Nat} (_hr : r < N)
    (ha : a < N) (hx : x < N) (hb : b < N) (h : Circular a x b) :
    Circular (spin N r a) (spin N r x) (spin N r b) := by
  unfold Circular spin at *
  split <;> split <;> split <;> omega

private theorem separated_spin {N r : Nat} {e f : Nat × Nat} (hr : r < N)
    (he : e.1 < N ∧ e.2 < N) (hf : f.1 < N ∧ f.2 < N)
    (h : Separates e f) :
    Separates (spin N r e.1, spin N r e.2) (spin N r f.1, spin N r f.2) := by
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact Or.inl ⟨circular_spin hr he.1 hf.1 he.2 h₁,
                   circular_spin hr he.2 hf.2 he.1 h₂⟩
  · exact Or.inr ⟨circular_spin hr he.1 hf.2 he.2 h₁,
                   circular_spin hr he.2 hf.1 he.1 h₂⟩

private theorem invalid_of_inner {a b x y m w : Nat}
    (hm : m + 2 ≤ w) (inner : samePair a b (m+1) w = true)
    (h : Separates (a,b) (x,y)) : validOtherPair m w x y = false := by
  simp only [samePair, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at inner
  simp only [Separates, Circular] at h
  rcases inner with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp [validOtherPair, samePair] <;> simp only [← Bool.decide_and, decide_eq_decide] <;> omega

/-- The edge at t is forced by parity, and its heights alternate with
the endpoints of each distinguished edge in cyclic height order. -/
def BlocksAt (N : Nat) (edge : Nat → Nat × Nat) (u v t : Nat) : Prop :=
  t < N ∧ OnEvenArc u v t ∧
  Separates (edge u) (edge t) ∧ Separates (edge v) (edge t)

local macro "check_intervals" : tactic => `(tactic|
  (simp only [OnEvenArc, Separates, Circular] <;> omega))

theorem plus_blocker {k u v : Nat} (hk : 3 ≤ k) (row : PlusRow k u v) :
    ∃ t, BlocksAt (4*k+1) (plusEdge k) u v t := by
  rcases row with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨odd,lower,upper,rfl⟩ |
                  ⟨odd,lower,upper,rfl⟩ | ⟨hk4,rfl,rfl⟩
  · refine ⟨2*k-1, ?_⟩
    unfold BlocksAt
    rw [plus_edge_value hk .row6, plus_edge_value hk .row16]
    by_cases hsmall : k = 3
    · rw [plus_edge_value hk (.row9 hsmall)]
      check_intervals
    · rw [plus_edge_value hk (.row8 (by omega))]
      check_intervals
  · refine ⟨4*k-2, ?_⟩
    unfold BlocksAt
    rw [plus_edge_value hk .row4, plus_edge_value hk .row13, plus_edge_value hk .row17]
    check_intervals
  · obtain ⟨i,rfl⟩ : ∃ i, u = 2*i+1 := ⟨u/2, by omega⟩
    refine ⟨4*k-6, ?_⟩
    unfold BlocksAt
    rw [show 2*k+(2*i+1)-1 = 2*k+2*i by omega,
        plus_edge_value hk (.row1 (i := i) (by omega)),
        plus_edge_value hk (.row10 (i := i) (by omega)), plus_edge_value hk .row13]
    check_intervals
  · obtain ⟨i,rfl⟩ : ∃ i, u = 2*i+1 := ⟨u/2, by omega⟩
    refine ⟨4*k-6, ?_⟩
    unfold BlocksAt
    rw [show 2*k+(2*i+1)+1 = 2*k+2*(i+1) by omega,
        plus_edge_value hk (.row1 (i := i) (by omega)),
        plus_edge_value hk (.row10 (i := i+1) (by omega)), plus_edge_value hk .row13]
    check_intervals
  · refine ⟨4*k-6, ?_⟩
    unfold BlocksAt
    rw [show 2*k = 2*k+2*0 by omega,
        plus_edge_value hk (.row10 (i := 0) hk4), plus_edge_value hk .row19,
        plus_edge_value hk .row13]
    check_intervals

theorem minus_blocker {k u v : Nat} (hk : 5 ≤ k) (row : MinusRow k u v) :
    ∃ t, BlocksAt (4*k-1) (minusEdge k) u v t := by
  rcases row with ⟨rfl,rfl⟩ | ⟨even,lower,upper,rfl⟩ | ⟨even,lower,upper,rfl⟩
  · refine ⟨2*k-1, ?_⟩
    unfold BlocksAt
    rw [minus_edge_value hk .row5, minus_edge_value hk .row11, minus_edge_value hk .row7]
    check_intervals
  · obtain ⟨i,rfl⟩ : ∃ i, u = 2*i+2 := ⟨(u-2)/2, by omega⟩
    refine ⟨2*k, ?_⟩
    unfold BlocksAt
    rw [minus_edge_value hk (.row2 (i := i) (by omega)), minus_edge_value hk .row8]
    by_cases hlast : i+4=k
    · rw [show 2*k+4+(2*i+2) = 4*k-2 by omega, minus_edge_value hk .row16]
      check_intervals
    · rw [show 2*k+4+(2*i+2) = 2*k+6+2*i by omega,
          minus_edge_value hk (.row14 (i := i) (by omega))]
      check_intervals
  · obtain ⟨j,rfl⟩ : ∃ j, u = 2*(j+1)+2 := ⟨(u-4)/2, by omega⟩
    refine ⟨2*k, ?_⟩
    unfold BlocksAt
    rw [show 2*k+2+(2*(j+1)+2) = 2*k+6+2*j by omega,
        minus_edge_value hk (.row2 (i := j+1) (by omega)),
        minus_edge_value hk (.row14 (i := j) (by omega)), minus_edge_value hk .row8]
    check_intervals

theorem blocked_of_row {N b r m w u v : Nat} {edge : Nat → Nat × Nat}
    (odd : N % 2 = 1) (hb : b < N) (hr : r < N) (hw : m+2 ≤ w)
    (huv : u < v) (hv : v < N)
    (bounds : ∀ j, j < N → (edge j).1 < N ∧ (edge j).2 < N)
    (pu : Paired N b u) (pv : Paired N b v)
    (dist : Distinguished N r m w (edge u) (edge v))
    (cert : ∃ t, BlocksAt N edge u v t) : BlockedRow N b r m w edge := by
  obtain ⟨t,ht,arc,cut⟩ := cert
  refine ⟨t, ht, paired_of_evenArc odd hb huv hv ht pu pv arc, ?_⟩
  rcases dist with ⟨_,h⟩ | ⟨_,h⟩
  · exact invalid_of_inner hw h (separated_spin hr (bounds v hv) (bounds t ht) cut.2)
  · exact invalid_of_inner hw h (separated_spin hr (bounds u (by omega)) (bounds t ht) cut.1)

end HardPetal.Omega
