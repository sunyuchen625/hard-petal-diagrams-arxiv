import BlockTheorem
import ChordLock

/-! Linear run counts under the substitutions in Theorem 1.5. -/
namespace HardPetal.Shield
open HardPetal.Chords HardPetal.Block HardPetal.Omega
variable {a b c x y z : Nat} {p q u v : Word} {m n : Nat → Bool}

theorem run_map (f : Nat → Nat) (p : Word)
    (h : ∀ x∈p, m (f x) = n x) : oddRuns m (p.map f) = oddRuns n p := by
  match p with
  | [] | [_] => rfl
  | a::b::t =>
    simp only [List.map_cons,oddRuns,h a (by simp),h b (by simp)]
    split
    · exact run_map f t (fun x hx => h x (by simp [hx]))
    · exact congrArg (1+·) (run_map f (b::t) (fun x hx => h x (by simp [hx])))

theorem add_one (m : Nat → Bool) (x : Nat) (p : Word) :
    oddRuns m (x::p) = oddRuns m p + 1 ∨ oddRuns m p = oddRuns m (x::p) + 1 := by
  match p with
  | [] => left; rfl
  | a::t =>
    rw [oddRuns]; split
    · exact (add_one m a t).symm
    · left; omega

theorem keep_right (m : Nat → Bool) (p q : Word) :
    oddRuns m q ≤ oddRuns m (p++q) + 1 := by
  match p with
  | [] => simp
  | [a] => have := add_one m a q; simp only [List.singleton_append]; omega
  | a::b::t =>
    rw [List.cons_append,List.cons_append,oddRuns]
    split
    · exact keep_right m t q
    · have h := keep_right m (b::t) q
      rw [List.cons_append] at h; omega

theorem keep_left (m : Nat → Bool) (p q : Word) :
    oddRuns m p ≤ oddRuns m (p++q) + 1 := by
  match p with
  | [] => simp [oddRuns]
  | [a] => simp [oddRuns]
  | a::b::t =>
    rw [List.cons_append,List.cons_append,oddRuns,oddRuns]
    split
    · exact keep_left m t q
    · have h := keep_left m (b::t) q
      rw [List.cons_append] at h; omega

theorem uniform_front {u : Word} {d : Bool} (e : ∀ y∈u, m y = d)
    (par : u.length%2=0) (q : Word) : oddRuns m (u++q) = oddRuns m q := by
  match u with
  | [] => rfl
  | [_] => simp at par
  | a::b::t =>
    have eq := (e a (by simp)).trans (e b (by simp)).symm
    rw [List.cons_append,List.cons_append,oddRuns,ite_eq_left eq]
    exact uniform_front (u:=t) (fun y hy => e y (by simp [hy])) (by simp at par;omega) q

theorem uniform_odd {u : Word} {d : Bool} (e : ∀ y∈u, m y = d)
    (par : u.length%2=1) (h : m z = d) (p q : Word) :
    oddRuns m (p++u++q) = oddRuns m (p++z::q) := by
  match p with
  | [] =>
    match u with
    | [] => contradiction
    | [a] =>
      match q with
      | [] => rfl
      | b::t => simp [oddRuns,e a (by simp),h]
    | a::b::t =>
      have eq := (e a (by simp)).trans (e b (by simp)).symm
      rw [List.nil_append,List.cons_append,List.cons_append,oddRuns,ite_eq_left eq]
      exact uniform_odd (u:=t) (fun y hy => e y (by simp [hy])) (by simp at par;omega) h [] q
  | [a] =>
    cases u with
    | nil => contradiction
    | cons b t =>
      simp only [List.nil_append,List.cons_append,oddRuns,e b (by simp),h]
      split
      · exact uniform_front (u:=t) (fun y hy => e y (by simp [hy])) (by simp at par;omega) q
      · exact congrArg (1+·) (uniform_odd e par h [] q)
  | a::b::t =>
    simp only [List.cons_append,oddRuns]
    split
    · exact uniform_odd e par h t q
    · exact congrArg (1+·) (uniform_odd e par h (b::t) q)
termination_by (p.length,u.length)

theorem uniform_even {d : Bool} (e : ∀ y∈u, m y = d)
    (par : u.length%2=0) (p q : Word) :
    oddRuns m (p++q) ≤ oddRuns m (p++u++q) := by
  match p with
  | [] => exact (uniform_front e par q).symm.le
  | [a] =>
    match u with
    | [] => simp
    | b::t =>
      by_cases h : m a=d
      · have same : m a=m b := h.trans (e b (by simp)).symm
        change oddRuns m (a::q) ≤ oddRuns m (a::b::(t++q))
        rw [oddRuns.eq_3,ite_eq_left same]
        exact (uniform_odd (u:=t) (fun y hy => e y (by simp [hy])) (by simp at par;omega) h [] q).symm.le
      · have diff : m a≠m b := fun k => h (k.trans (e b (by simp)))
        have g := uniform_front e par q
        rw [List.cons_append] at g
        change oddRuns m (a::q) ≤ oddRuns m (a::b::(t++q))
        rw [oddRuns.eq_3,ite_eq_right diff,g]
        have := add_one m a q
        omega
  | a::b::t =>
    simp only [List.cons_append,oddRuns]
    split
    · exact uniform_even e par t q
    · exact Nat.add_le_add_left (uniform_even e par (b::t) q) 1

end HardPetal.Shield
#print axioms HardPetal.Shield.uniform_odd
#print axioms HardPetal.Shield.uniform_even
