import HardPetal.FigureEight
import HardPetal.GammaSuperRigid

/-! The odd-run test in Section 2. No planarity facts are assumed.
A complete matching of a linear list is given by pairsAdj and an even
length. The hole is the missing basepoint. All cyclic cuts are allowed. -/
namespace HardPetal.Chords

/-- Cancel equal neighbors from the left of the current run. -/
def oddRuns (m : Nat → Bool) : Word → Nat
  | [] => 0
  | [_] => 1
  | x :: y :: l =>
    if m x = m y then oddRuns m l else 1 + oddRuns m (y :: l)

/-- Each maximal run contributes its parity. -/
theorem run_contribution {m : Nat → Bool} (c : Bool) (u l : Word)
    (same : ∀ x ∈ u, m x = c) (h : ∀ y t, l = y::t → c ≠ m y) :
    oddRuns m (u ++ l) = u.length%2 + oddRuns m l := by
  match u with
  | [] => simp
  | [a] =>
    cases l with
    | nil => rfl
    | cons y t =>
      have e : m a ≠ m y := by rw [same a (by simp)]; exact h y t rfl
      simp [oddRuns,e]
  | a::b::t =>
    have e : m a = m b := (same a (by simp)).trans (same b (by simp)).symm
    have r := run_contribution c t l (fun x hx => same x (by simp [hx])) h
    rw [List.cons_append,List.cons_append,oddRuns,ite_eq_left e,r]
    simp only [List.length_cons]; omega

private theorem toggle (m : Nat → Bool) (a : Nat) (l : Word) :
    oddRuns m (a::l) = oddRuns m l + 1 ∨ oddRuns m l = oddRuns m (a::l) + 1 := by
  match l with
  | [] => left; rfl
  | b::t =>
    rw [oddRuns]; split
    · exact (toggle m b t).symm
    · left; omega

def complete (m : Nat → Bool) (l : Word) : Prop :=
  l.length%2=0 ∧ ∀ e ∈ pairsAdj l, m e.1 = m e.2

theorem complete_iff (m : Nat → Bool) (l : Word) :
    complete m l ↔ oddRuns m l = 0 := by
  match l with
  | [] => simp [complete,pairsAdj,oddRuns]
  | [_] => simp [complete,oddRuns]
  | a::b::t =>
    have ch : complete m (a::b::t) ↔ m a=m b ∧ complete m t := by
      simp only [complete,pairsAdj,List.forall_mem_cons,List.length_cons]
      constructor
      · rintro ⟨h,he,hp⟩; exact ⟨he,by omega,hp⟩
      · rintro ⟨he,h,hp⟩; exact ⟨by omega,he,hp⟩
    rw [ch,complete_iff m t,oddRuns]
    split <;> simp_all

def oneHole (m : Nat → Bool) (l : Word) : Prop :=
  ∃ u b v, l = u ++ b::v ∧ complete m u ∧ complete m v

private theorem even_prefix (m : Nat → Bool) (u v : Word) (hu : complete m u) :
    oddRuns m (u++v) = oddRuns m v := by
  match u with
  | [] => rfl
  | [_] => have := hu.1; simp at this
  | a::b::t =>
    rw [complete_iff,oddRuns] at hu
    split at hu
    · rename_i h
      rw [List.cons_append,List.cons_append,oddRuns,ite_eq_left h]
      exact even_prefix m t v ((complete_iff m t).mpr hu)
    · omega

theorem oneHole_iff (m : Nat → Bool) (l : Word) :
    oneHole m l ↔ oddRuns m l = 1 := by
  constructor
  · rintro ⟨u,b,v,rfl,h,g⟩
    rw [even_prefix m u _ h]
    have := (complete_iff m v).mp g
    have := toggle m b v
    omega
  · intro h
    match l with
    | [] => contradiction
    | [a] => exact ⟨[],a,[],rfl,by simp [complete,pairsAdj],by simp [complete,pairsAdj]⟩
    | a::b::t =>
      rw [oddRuns] at h
      split at h
      · rename_i he
        obtain ⟨u,c,v,rfl,h₁,h₂⟩ := (oneHole_iff m t).mpr h
        refine ⟨a::b::u,c,v,rfl,?_,h₂⟩
        rw [complete_iff,oddRuns,ite_eq_left he]
        exact (complete_iff m u).mp h₁
      · exact ⟨[],a,b::t,rfl,by simp [complete,pairsAdj],
          (complete_iff m _).mpr (by omega)⟩

def side (a b z : Nat) : Bool := decide (min a b < z ∧ z < max a b)

/-- No chord of the matching based at the head of q crosses the pair
(a,b). This pair itself has both marks false. -/
def isolated (q : Word) : Prop :=
  ∃ a b, (a,b) ∈ pairsAtZero q ∧
    ∀ e ∈ pairsAtZero q, side a b e.1 = side a b e.2

def edgeTest : Word → Nat
  | a::b::l => oddRuns (side a b) l
  | _ => 0

def tests (p : Word) := (List.range p.length).map fun i => edgeTest (rotPos i p)

private theorem separate_pair (a b : Nat) (l : Word)
    (h : (a,b) ∈ pairsAdj l) :
    ∃ u v, l = u ++ a::b::v ∧ u.length%2 = 0 := by
  match l with
  | [] | [_] => simp [pairsAdj] at h
  | c::d::t =>
    rw [pairsAdj,List.mem_cons] at h
    rcases h with e|e
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact ⟨[],t,rfl,rfl⟩
    · obtain ⟨u,v,rfl,hu⟩ := separate_pair a b t e
      exact ⟨c::d::u,v,rfl,by simp; omega⟩

private theorem rotate (a b z : Nat) (u v : Word) :
    CyclicEq (z::(u ++ a::b::v)) (a::b::(v ++ z::u)) := by
  refine ⟨(z::u).length,?_⟩
  simpa using rotPos_append_swap (z::u) (a::b::v) (by left; simp)

theorem tests_iff {p : Word} (ho : p.length%2 = 1) :
    1 ∈ tests p ↔ ∃ q, CyclicEq p q ∧ isolated q := by
  rw [tests,List.mem_map]
  constructor
  · rintro ⟨i,_,h⟩
    have he : CyclicEq p (rotPos i p) := ⟨i,rfl⟩
    generalize rotPos i p = r at he h
    match r with
    | [] | [_] => contradiction
    | a::b::l =>
      obtain ⟨v,z,u,rfl,hv,hu⟩ := (oneHole_iff (side a b) l).mpr h
      refine ⟨_,cyclicEq_trans he (cyclicEq_symm (rotate a b z u v)),a,b,?_⟩
      rw [pairsAtZero,pairsAdj_append_even _ _ hu.1,pairsAdj]
      constructor
      · simp
      · intro e h
        rcases List.mem_append.mp h with h|h
        · exact hu.2 e h
        · rcases List.mem_cons.mp h with rfl|h
          · simp only [side,decide_eq_decide]; omega
          · exact hv.2 e h
  · rintro ⟨q,he,a,b,hm,h⟩
    have len := cyclicEq_length he
    match q with
    | [] => simp [pairsAtZero] at hm
    | z::l =>
      rw [pairsAtZero] at hm h
      obtain ⟨u,v,rfl,hu⟩ := separate_pair a b l hm
      rw [pairsAdj_append_even _ _ hu,pairsAdj] at h
      have sub₁ : complete (side a b) u :=
        ⟨hu,fun e he => h e (List.mem_append.mpr (.inl he))⟩
      have sub₂ : complete (side a b) v :=
        ⟨by simp at len; omega, fun e he =>
          h e (List.mem_append.mpr (.inr (List.mem_cons.mpr (.inr he))))⟩
      obtain ⟨i,hi⟩ := cyclicEq_trans he (rotate a b z u v)
      refine ⟨i%p.length,List.mem_range.mpr (Nat.mod_lt _ (by omega)),?_⟩
      rw [rotPos_mod,hi,edgeTest]
      exact (oneHole_iff _ _).mp ⟨v,z,u,rfl,sub₂,sub₁⟩

theorem example_counts :
    tests FigureEight.f = [5,3,3,7,3,3,5,3,3] ∧
    tests g0Word = [3,3,3,5,3,3,5,3,3] := by decide +kernel

theorem neither_isolated :
    ¬ (∃ q, CyclicEq FigureEight.f q ∧ isolated q) ∧
    ¬ (∃ q, CyclicEq g0Word q ∧ isolated q) := by
  rw [← tests_iff (p := FigureEight.f) (by decide),← tests_iff (p := g0Word) (by decide),
    example_counts.1,example_counts.2]
  decide

end HardPetal.Chords
#print axioms HardPetal.Chords.run_contribution
#print axioms HardPetal.Chords.oneHole_iff
#print axioms HardPetal.Chords.tests_iff
#print axioms HardPetal.Chords.example_counts
#print axioms HardPetal.Chords.neither_isolated
