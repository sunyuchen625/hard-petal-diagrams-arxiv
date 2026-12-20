import Opening

/-! Leave a gap of k heights at the fixed cut d. Deletions, exchanges
and insertions inside the gap act in the same way on every outside band. -/
namespace HardPetal.Fixed
open HardPetal.Block HardPetal.Chords HardPetal.Omega

def skip (d k x : Nat) := if x<d then x else x+k
def band (d k : Nat) (A : Word) := A.map (skip d k)

@[simp] theorem band_length (d k : Nat) (A : Word) : (band d k A).length=A.length := by
  simp [band]

@[simp] theorem band_nil (d k : Nat) : band d k [] = [] := rfl

@[simp] theorem band_zero (d : Nat) (A : Word) : band d 0 A = A := by
  have eq : skip d 0 = id := by funext i; simp [skip]
  simp [band,eq]

theorem outside {d k x : Nat} (lo : d≤x) (hi : x<d+k) (A : Word) : x ∉ band d k A := by
  intro h
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
  unfold skip at lo hi
  split at lo <;> split at hi <;> omega

theorem lower {d k x : Nat} (lo : d≤x) (hi : x≤d+k) (A : Word) :
    (band d (k+2) A).map (dec x) = band d k A := by
  simp only [band,List.map_map]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply,skip,dec]
  split <;> split <;> omega

theorem raiseBand {d k x : Nat} (lo : d≤x) (hi : x≤d+k) (A : Word) :
    (band d k A).map (gShift x) = band d (k+2) A := by
  simp only [band,List.map_map]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply,skip,gShift]
  split <;> split <;> omega

theorem fixed {d k x y : Nat} (lo : d≤x) (mid : x≤y) (hi : y+1<d+k) (A : Word) :
    (band d k A).map (swapMW x y) = band d k A := by
  simp only [band,List.map_map]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply,skip,swapMW]
  repeat' split
  all_goals omega

theorem atPair (a b : Nat) (l r : Word) (e : l.length%2=0) :
    (a,b) ∈ pairsAdj (l++[a,b]++r) := by
  rw [List.append_assoc,pairsAdj_append_even _ _ e]
  simp [pairsAdj]

end HardPetal.Fixed
