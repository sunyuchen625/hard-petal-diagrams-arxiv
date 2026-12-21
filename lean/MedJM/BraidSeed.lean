import AlternatingCosts

namespace HardPetal.MedJM.Braided
open Chords Block Omega Shield
variable {p q : Word} {s d k i t N : ℕ}

/-- Remark 4.4 read from label 1 backwards, then subtract 1 from every height. -/
def entry (s j : ℕ) := if j%2=0 then j/2 else s+1+j/2

def seed (s : ℕ) : Word := (List.range (2*s+1)).map (entry s)

theorem seed_alternates (h : 2≤s) : Alternating (seed s) s := by
  have l : (seed s).length=2*s+1 := by simp [seed]
  have atCut (i : ℕ) (u : i<2*s+1) : (seed s)[i]! = entry s i := by
    rw [getElem!_pos _ _ (by omega)]
    simp [seed]
  refine ⟨?_,h,l,?_,?_,by rw [atCut 1 (by omega)];simp [entry]⟩
  · refine IsPetalWord.of_nodup_lt (by omega) (by omega) (List.nodup_range.map_on ?_) ?_
    · intro a b c e g
      simp only [List.mem_range] at b e
      unfold entry at g
      split at g <;> split at g <;> omega
    intro x m
    obtain ⟨i,g,rfl⟩ := List.mem_map.mp m
    have := List.mem_range.mp g
    unfold entry
    split <;> omega
  · intro i u
    rw [atCut _ (by omega)]
    unfold entry
    split <;> omega
  intro i u
  rw [atCut _ (by omega)]
  unfold entry
  split <;> omega

/-- In reverse order the triple of Definition 4.5 is k, 2d+3, k+1 in
one-based labels. The first of those is the last item of the prefix. -/
def shift (k x : ℕ) := if x<k then x else x+1

def stabilize (k : ℕ) (p : Word) : Word :=
  ((p.take (2*k-1)).map (shift k) ++ [p.length+1,k]) ++
    (p.drop (2*k-1)).map (shift k)

theorem rearrange (k : ℕ) (p : Word) :
    (stabilize k p).Perm ([p.length+1,k] ++ p.map (shift k)) := by
  unfold stabilize
  have e := (List.perm_append_comm (l₁:=(p.take (2*k-1)).map (shift k))
    (l₂:=[p.length+1,k])).append_right ((p.drop (2*k-1)).map (shift k))
  rwa [List.append_assoc (as:=[p.length+1,k]),←List.map_append,List.take_append_drop] at e

theorem grow (k : ℕ) (p : Word) : (stabilize k p).length=p.length+2 := by
  simpa using (rearrange k p).length_eq

theorem valid (h : Alternating p d) (b : k≤d) : IsPetalWord (stabilize k p) := by
  have l := h.size
  have v := grow k p
  have g := rearrange k p
  have old (x : ℕ) (u : x∈p.map (shift k)) : x≤p.length ∧ x≠k := by
    obtain ⟨y,t,rfl⟩ := List.mem_map.mp u
    have := h.valid.mem_lt t
    unfold shift
    split <;> omega
  refine IsPetalWord.of_nodup_lt (by omega) (by omega) (g.nodup_iff.mpr ?_) ?_
  · refine List.nodup_append.mpr ⟨by simp; omega, h.valid.nodup.map ?_,?_⟩
    · intro a c e
      unfold shift at e
      split at e <;> split at e <;> omega
    intro a m x u
    have := old x u
    simp at m
    omega
  intro x m
  rcases List.mem_append.mp (g.mem_iff.mp m) with z|z
  · simp at z
    omega
  have := old x z
  omega

end HardPetal.MedJM.Braided
