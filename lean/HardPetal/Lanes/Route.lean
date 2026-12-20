import Std

/-!
A nondeterministically supplied routing certificate is just a list of
masked shifts. Its only privilege is to *copy* a row. Every bit plane,
including the validity bit and any rank, uses the very same switches.
The conclusion below applies to an arbitrary natural input, not to a
digest or a sample of the columns.
-/
namespace HardPetal.Lanes
abbrev on (x i : Nat) : Prop := x.testBit i = true

def span (n : Nat) := (1 <<< n) - 1

@[simp] theorem on_span {n i : Nat} : on (span n) i ↔ i<n := by
  simp [on, span, Nat.shiftLeft_eq]

@[simp] theorem on_zero {i : Nat} : ¬on 0 i := by simp [on]
@[simp] theorem on_and {x y i : Nat} : on (x &&& y) i ↔ on x i ∧ on y i := by
  simp [on,Nat.testBit_and]
@[simp] theorem on_or {x y i : Nat} : on (x ||| y) i ↔ on x i ∨ on y i := by
  simp [on,Nat.testBit_or]
@[simp] theorem on_xor {x y i : Nat} : on (x ^^^ y) i ↔ ¬(on x i ↔ on y i) := by
  simp only [on,Nat.testBit_xor]
  cases x.testBit i <;> cases y.testBit i <;> decide

def select (mask yes no : Nat) := no ^^^ (mask &&& (yes ^^^ no))

theorem selected {mask yes no i : Nat} (h : on mask i) :
    (select mask yes no).testBit i = yes.testBit i := by
  unfold on at h
  simp only [select,Nat.testBit_xor,Nat.testBit_and,h]
  cases no.testBit i <;> cases yes.testBit i <;> rfl

theorem skipped {mask yes no i : Nat} (h : ¬ on mask i) :
    (select mask yes no).testBit i = no.testBit i := by
  unfold on at h
  simp only [select,Nat.testBit_xor,Nat.testBit_and,Bool.not_eq_true _ |>.mp h]
  cases no.testBit i <;> rfl

inductive Switch
  | right (d mask : Nat)
  | left (d mask : Nat)
  | swap (d mask : Nat)

def Switch.run (x : Nat) : Switch → Nat
  | .right d m => select m (x >>> d) x
  | .left d m => select m (x <<< d) x
  | .swap d m => select m (x >>> d) (select (m <<< d) (x <<< d) x)

abbrev Route := List Switch
def route (r : Route) (x : Nat) := r.foldl Switch.run x

theorem Switch.origin (s : Switch) {i x : Nat} (ok : on (s.run x) i) :
    ∃ j, on x j ∧ ∀ y : Nat, (s.run y).testBit i = y.testBit j := by
  cases s with
  | right d m =>
    by_cases h : on m i
    · have e (y : Nat) : (Switch.run y (.right d m)).testBit i = y.testBit (d+i) := by
        rw [Switch.run,selected h,Nat.testBit_shiftRight]
      exact ⟨_,(e x).symm.trans ok,e⟩
    · have e (y : Nat) : (Switch.run y (.right d m)).testBit i = y.testBit i :=
        skipped h
      exact ⟨_,(e x).symm.trans ok,e⟩
  | left d m =>
    by_cases h : on m i
    · have a := ok
      unfold on at a
      rw [Switch.run,selected h,Nat.testBit_shiftLeft,Bool.and_eq_true] at a
      refine ⟨i-d,a.2,fun y => ?_⟩
      rw [Switch.run,selected h,Nat.testBit_shiftLeft,a.1,Bool.true_and]
    · have e (y : Nat) : (Switch.run y (.left d m)).testBit i = y.testBit i :=
        skipped h
      exact ⟨_,(e x).symm.trans ok,e⟩
  | swap d m =>
    by_cases h : on m i
    · have e (y : Nat) : (Switch.run y (.swap d m)).testBit i = y.testBit (d+i) := by
        rw [Switch.run,selected h,Nat.testBit_shiftRight]
      exact ⟨_,(e x).symm.trans ok,e⟩
    by_cases l : on (m <<< d) i
    · have a := ok
      unfold on at a
      rw [Switch.run,skipped h,selected l,Nat.testBit_shiftLeft,Bool.and_eq_true] at a
      refine ⟨i-d,a.2,fun y => ?_⟩
      rw [Switch.run,skipped h,selected l,Nat.testBit_shiftLeft,a.1,Bool.true_and]
    · have e (y : Nat) : (Switch.run y (.swap d m)).testBit i = y.testBit i := by
        rw [Switch.run,skipped h,skipped l]
      exact ⟨_,(e x).symm.trans ok,e⟩

theorem origin (r : Route) {i x : Nat} (ok : on (route r x) i) :
    ∃ j, on x j ∧ ∀ y : Nat, (route r y).testBit i = y.testBit j := by
  induction r generalizing x with
  | nil => exact ⟨i,ok,fun _ => rfl⟩
  | cons s r ih =>
    obtain ⟨a,ha,ka⟩ := ih (x := s.run x) ok
    obtain ⟨j,hj,kj⟩ := s.origin ha
    exact ⟨j,hj,fun y => (ka (s.run y)).trans (kj y)⟩

def subset (a b : Nat) : Bool := Nat.beq (a &&& b) a

theorem subset_spec {a b i : Nat} (h : subset a b = true) (ha : on a i) : on b i := by
  have e : a &&& b = a := Nat.eq_of_beq_eq_true h
  exact (on_and.mp (show on (a &&& b) i by rwa [e])).2

theorem copy {r : Route} {rows guard i : Nat}
    (h : subset guard (route r (span rows)) = true) (hi : on guard i) :
    ∃ j, j<rows ∧ ∀ y : Nat, (route r y).testBit i = y.testBit j := by
  obtain ⟨j,b,k⟩ := origin r (subset_spec h hi)
  exact ⟨j,on_span.mp b,k⟩

end HardPetal.Lanes
