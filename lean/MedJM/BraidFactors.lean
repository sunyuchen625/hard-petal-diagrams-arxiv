import BraidReading

namespace HardPetal.MedJM.Braided
open Chords Block Omega Shield
variable {p q : Word} {s d k i t N : ℕ}

/-- The indices of the U-factors after the leading full twist, in product
order (Lee and Lee, Corollaries 3.21 and 4.11). The last factor acts first. -/
def factors (s t : ℕ) : List ℕ :=
  let r := t%s
  let block := (List.range (s-1)).map fun i => i+2
  (List.replicate (t/s-1) block).flatten ++
    (List.range (r-1)).map (fun i => (s*(i+1)+r-1)/r)

def recipe (s t : ℕ) := (factors s t).foldr stabilize (seed s)

theorem remainder (a : 2≤s) (c : Nat.Coprime s t) : 0<t%s := by
  by_contra! h
  have := c.eq_one_of_dvd (Nat.dvd_of_mod_eq_zero (by omega))
  omega

theorem factors_length (a : 2≤s) (b : s<t) (c : Nat.Coprime s t) :
    s+(factors s t).length = t-t/s := by
  have m := Nat.div_pos (le_of_lt b) (by omega : 0<s)
  have r := remainder a c
  have j := Nat.div_add_mod t s
  have g : (t/s-1)*(s-1)+s+t/s = s*(t/s)+1 := by
    rw [Nat.mul_sub,Nat.sub_mul,Nat.one_mul,Nat.mul_one,mul_comm (t/s) s]
    have z := Nat.mul_le_mul_left s m
    rw [Nat.mul_one] at z
    have y := Nat.mul_le_mul_right (t/s-1) (by omega : 1≤s)
    rw [Nat.one_mul, Nat.mul_comm s, Nat.sub_mul,Nat.one_mul,mul_comm (t/s)] at y
    omega
  simp only [factors,List.length_append,List.length_flatten,List.map_replicate,
    List.sum_replicate,smul_eq_mul,List.length_map,List.length_range]
  omega

theorem factors_range (a : 2≤s) (c : Nat.Coprime s t) (g : k∈factors s t) :
    2≤k ∧ k≤s := by
  rcases List.mem_append.mp g with u|u
  · obtain ⟨x,m,f⟩ := List.mem_flatten.mp u
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp m
    obtain ⟨i,v,rfl⟩ := List.mem_map.mp f
    have := List.mem_range.mp v
    omega
  obtain ⟨i,v,rfl⟩ := List.mem_map.mp u
  have q := List.mem_range.mp v
  have r := remainder a c
  have w := Nat.mod_lt t (by omega : 0<s)
  have j : s≤s*(i+1) := by rw [Nat.mul_succ];omega
  have o := Nat.mul_le_mul_left s (by omega : i+1≤t%s)
  change 2 ≤ (s*(i+1)+t%s-1)/(t%s) ∧ (s*(i+1)+t%s-1)/(t%s)≤s
  constructor
  · apply (Nat.le_div_iff_mul_le r).mpr;omega
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul r).mpr
  rw [Nat.succ_mul];omega

theorem iterate (a : 2≤s) (ks : List ℕ) (g : ∀ k∈ks, 2≤k ∧ k≤s) :
    Alternating (ks.foldr stabilize (seed s)) (s+ks.length) := by
  induction ks with
  | nil => exact seed_alternates a
  | cons k ks ih =>
    have m := g k (by simp)
    have f := ih (fun j u => g j (List.mem_cons_of_mem _ u))
    exact step f m.1 (by omega : k≤s+ks.length)

theorem representative (a : 2≤s) (b : s<t) (c : Nat.Coprime s t) :
    Alternating (recipe s t) (t-t/s) := by
  rw [←factors_length a b c]
  exact iterate a _ (fun _ g => factors_range a c g)

end HardPetal.MedJM.Braided
