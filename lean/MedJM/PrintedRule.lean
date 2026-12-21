import NonincreaseTable

namespace HardPetal.MedJM.S1
open FigureEight
variable {p q u v : Word} {H B n k : ℕ}

inductive Letter
  | I (j m : ℕ) (rev : Bool)
  | X (h m w : ℕ)
  | D (m : ℕ)
  | R
  deriving DecidableEq

/-- The input is read from height zero. A deletion may straddle the cut.
The subscript of X is a height, not a position in the current word. -/
def read (p : Word) : Letter → Word × StepWitness
  | .I j m r => (p,.tPlus j m r)
  | .X h m w => (rotPos (p.idxOf h) p,.xMove m w)
  | .D m =>
    let a := rotPos (p.idxOf m) p
    (if a.take 2=[m,m+1] then a else rotPos (p.idxOf (m+1)) p,.tMinus)
  | .R => (p,.rot)

def based (w : Word) : Letter → Bool
  | .X h _ _ => w.head? == some h
  | .D m => (w.take 2 == [m,m+1]) || (w.take 2 == [m+1,m])
  | _ => true

theorem origin (p : Word) (x : Letter) : CyclicEq p (read p x).1 := by
  cases x with
  | I | R => exact cyclicEq_refl p
  | X h _ _ => exact ⟨p.idxOf h,rfl⟩
  | D m =>
    simp only [read]
    split
    · exact ⟨p.idxOf m,rfl⟩
    · exact ⟨p.idxOf (m+1),rfl⟩

inductive Record (B : ℕ) : Word → List Letter → Word → ℕ → ℕ → Prop
  | nil {p : Word} : p.length≤B → p.head?=some 0 → Record B p [] p p.length 0
  | cons {p : Word} {x : Letter} {xs : List Letter} {u q : Word} {H k : ℕ} :
    p.head?=some 0 → based (read p x).1 x=true →
    applyWitness B (read p x).1 (read p x).2=some u →
    Record B (fromZero u) xs q H k →
    Record B p (x::xs) q (max p.length H) (k+if p.length<u.length then 1 else 0)

private theorem prepend (r : ReachableNonincreasing p u) (a : p.length≤B)
    (g : ReachableWithInsertions B k u v) : ReachableWithInsertions B k p v := by
  cases g with
  | finish _ z => exact .finish a (r.trans z)
  | insert _ z i t => exact .insert a (r.trans z) i t

private theorem cut (r : CyclicEq p q) : ReachableNonincreasing p q :=
  .step (.cyclic r) (cyclicEq_length r).ge (.refl _)

private theorem lift {D : ℕ} (s : H≤D) (g : ReachableWithInsertions H k p q) :
    ReachableWithInsertions D k p q := by
  induction g with
  | finish a z => exact .finish (a.trans s) z
  | insert a z i _ h => exact .insert (a.trans s) z i h

theorem Record.sound {xs : List Letter} (g : Record B p xs q H k) :
    p.length≤H ∧ H≤B ∧ ReachableWithInsertions H k p q := by
  induction g with
  | nil h _ => exact ⟨le_rfl,h,.finish le_rfl (.refl _)⟩
  | @cons p x xs u q H k _ _ e z ih =>
    obtain ⟨a,t,l⟩ := applyWitness_sound e
    have b := origin p x
    have c := cyclicEq_length b
    have j : CyclicEq u (fromZero u) := ⟨u.idxOf 0,rfl⟩
    have h := cyclicEq_length j
    refine ⟨le_max_left _ _,by omega,?_⟩
    have f := prepend (cut j) (show u.length≤H by omega) ih.2.2
    have m := lift (le_max_right p.length H) f
    split
    · exact .insert (by omega) (cut b) (l.increases_iff_tPlus.mp (by omega)) m
    · exact prepend ((cut b).trans (.step l (by omega) (.refl _))) (by omega) m

end HardPetal.MedJM.S1
