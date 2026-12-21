import TrailLemmas

namespace HardPetal.Exchange
open Omega
variable {p q : Word} {N b j r u v m w t : ℕ}

/- Index interfaces for arbitrary lists, using the local calculations of
OmegaPairing and Lemma21 without changing their declaration inventories. -/
theorem pairsAdj_indices (p : Word) (e : Nat × Nat) :
    e ∈ pairsAdj p ↔ ∃ i, i+1 < p.length ∧ i%2=0 ∧ e = (p[i]!,p[i+1]!) := by
  match p with
  | [] | [_] => simp [pairsAdj]
  | x :: y :: t =>
    rw [pairsAdj, List.mem_cons, pairsAdj_indices t]
    constructor
    · rintro (rfl | ⟨i, hi, hp, rfl⟩)
      · exact ⟨0, by simp, rfl, rfl⟩
      · exact ⟨i+2, by simp; omega, by omega, rfl⟩
    · rintro ⟨i, hi, hp, he⟩
      cases i with
      | zero => exact Or.inl he
      | succ i => cases i with
        | zero => omega
        | succ i => exact Or.inr ⟨i, by simp at hi; omega, by omega, he⟩

theorem pairsAtZero_indices (p : Word) (e : Nat × Nat) :
    e ∈ pairsAtZero p ↔ ∃ i, i+1 < p.length ∧ i%2=1 ∧ e = (p[i]!,p[i+1]!) := by
  cases p with
  | nil => simp [pairsAtZero]
  | cons x t =>
    rw [pairsAtZero, pairsAdj_indices]
    constructor
    · rintro ⟨i, hi, hp, he⟩
      exact ⟨i+1, by simp; omega, by omega, he⟩
    · rintro ⟨i, hi, hp, he⟩
      cases i with
      | zero => omega
      | succ i => exact ⟨i, by simp at hi; omega, by omega, he⟩

theorem orbitWord_getElem_false {p : Word} (hp : 0 < p.length) (r s i : Nat)
    (hi : i < p.length) :
    (orbitWord p r s false)[i]! = spin p.length r (p[(i + s) % p.length]!) := by
  have hlen : (orbitWord p r s false).length = p.length := orbitWord_length p r s false
  rw [getElem!_pos _ i (by omega)]
  simp only [orbitWord, Bool.false_eq_true, ↓reduceIte]
  rw [rotPos_getElem (by simpa using hp) s i (by simpa using hi)]
  simp only [List.length_map, List.getElem_map]
  rw [getElem!_pos p _ (Nat.mod_lt _ hp)]

def edge (p : Word) (t : ℕ) := (p[t]!,p[(t+1)%p.length]!)

def rotated (p : Word) (r t : ℕ) :=
  (spin p.length r (edge p t).1, spin p.length r (edge p t).2)

theorem pairs (g : IsPetalWord p) (l : b<p.length) (r : ℕ) (e : ℕ × ℕ) :
    e ∈ pairsAtZero (orbitWord p r b false) ↔
    ∃ i, i<p.length ∧ Paired p.length b i ∧ e = rotated p r i := by
  rw [pairsAtZero_indices,orbitWord_length]
  have z := g.2.1
  have o := g.1
  have view (i : ℕ) (h : i+1<p.length) :
      ((orbitWord p r b false)[i]!, (orbitWord p r b false)[i+1]!) =
        rotated p r ((i+b)%p.length) := by
    rw [orbitWord_getElem_false z r b i (by omega),orbitWord_getElem_false z r b _ h]
    simp only [rotated,edge,show i+1+b=i+b+1 by omega,Nat.mod_add_mod]
  constructor
  · rintro ⟨i,h,m,rfl⟩
    refine ⟨_,Nat.mod_lt _ z,?_,view i h⟩
    unfold Paired
    by_cases j : i+b<p.length
    · rw [Nat.mod_eq_of_lt j]; split <;> omega
    rw [Nat.mod_eq_sub_mod (by omega : p.length ≤ i+b),
      Nat.mod_eq_of_lt (by omega : i+b-p.length<p.length)]
    split <;> omega
  rintro ⟨i,h,m,rfl⟩
  unfold Paired at m
  split at m
  · refine ⟨i-b,by omega,m,?_⟩
    rw [view _ (by omega),show i-b+b=i by omega,Nat.mod_eq_of_lt h]
  refine ⟨i+p.length-b,by omega,m,?_⟩
  rw [view _ (by omega),show i+p.length-b+b=i+p.length by omega,Nat.add_mod_right,
    Nat.mod_eq_of_lt h]

end HardPetal.Exchange
