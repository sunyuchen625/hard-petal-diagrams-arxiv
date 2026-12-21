import PrintedRule

namespace HardPetal.MedJM.S1
open FigureEight
variable {p q u v : Word} {H B n k : ℕ}

def run (B : ℕ) (p : Word) : List Letter → Option (Word × ℕ × ℕ)
  | [] => if p.length≤B ∧ p.head?=some 0 then some (p,p.length,0) else none
  | x::xs =>
    if p.head?=some 0 ∧ based (read p x).1 x=true then
      match applyWitness B (read p x).1 (read p x).2 with
      | none => none
      | some u =>
        match run B (fromZero u) xs with
        | none => none
        | some (w,r,j) => some (w,max p.length r,j+if p.length<u.length then 1 else 0)
    else none

theorem checked {xs : List Letter} (h : run B p xs=some (q,H,k)) :
    Record B p xs q H k := by
  induction xs generalizing p H k with
  | nil =>
    rw [run] at h
    split at h
    · next z => cases h; exact .nil z.1 z.2
    contradiction
  | cons x xs ih =>
    rw [run] at h
    split at h
    · next s =>
      split at h
      · contradiction
      next u e =>
        split at h
        · contradiction
        next w r j t =>
          cases h
          exact .cons s.1 s.2 e (ih t)
    contradiction

structure Line where
  p : Word
  q : Word
  H : ℕ
  k : ℕ
  steps : List Letter

def Line.matches (z : Line) :=
  isPetalWordB z.p && decide (run z.H z.p z.steps=some (z.q,z.H,z.k))

theorem Line.reading {z : Line} (g : z.matches=true) :
    IsPetalWord z.p ∧ Record z.H z.p z.steps z.q z.H z.k ∧
    ReachableWithInsertions z.H z.k z.p z.q ∧ Space.related z.p z.q := by
  simp only [Line.matches,Bool.and_eq_true,decide_eq_true_eq,isPetalWordB_true_iff] at g
  have e := checked g.2
  exact ⟨g.1,e,e.sound.2.2,Space.path g.1 e.sound.2.2.bounded⟩

end HardPetal.MedJM.S1
