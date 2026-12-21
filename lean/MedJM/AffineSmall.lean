import AffinePositive
import AffineNegative

namespace HardPetal.AffineTest
open Angular Flat Zone
noncomputable section
variable {n i j k b d e p : ℕ} {w : Word} {G H : Type} [Group G] [CommGroup H] {a : ℕ → G}

open PetalSmall

def diverse (w : Word) :=
  distinguish (F 3) 2 1 w ∨ distinguish (F 5) 2 1 w ∨ distinguish (F 7) 2 1 w

def attempt (n : ℕ) (w : Word) (p : ℕ) (v : Word) : Bool :=
  if p=3 then probe 3 2 1 n w 2 2 v else
  if p=5 then probe 5 2 1 n w 4 4 v else probe 7 2 1 n w 6 6 v

def confirm (n : ℕ) (t : List (Word × ℕ × Word)) : Bool :=
  ((((List.range (2*n)).map (·+1)).permutations'.map (0::·)).filter gapFree).all fun w =>
    t.any fun r => w==r.1 && attempt n w r.2.1 r.2.2

theorem confirmed {t} (f : Legal w n) (k : confirm n t=true)
    (h : w∈words (2*n)) (g : gapFree w=true) : diverse w := by
  have u := ((List.permutations_perm_permutations' ((List.range (2*n)).map (·+1))).map
    (0::·)).mem_iff.mp h
  obtain ⟨⟨_,p,v⟩,_,e⟩ := List.any_eq_true.mp (List.all_eq_true.mp k w
    (List.mem_filter.mpr ⟨u,g⟩))
  have z : attempt n w p v=true := (Bool.and_eq_true_iff.mp e).2
  unfold attempt at z
  split at z
  · exact .inl (accepted f z)
  split at z
  · exact .inr (.inl (accepted f z))
  exact .inr (.inr (accepted f z))

def table5 : List (Word × ℕ × Word) := [
  ([0,2,4,1,3],3,[0,2,2,1,0]),
  ([0,3,1,4,2],3,[0,2,1,1,0])]

def table7 : List (Word × ℕ × Word) := [
  ([0,2,4,1,6,3,5],5,[0,1,2,3,3,1,0]),
  ([0,2,4,6,1,3,5],3,[0,1,2,2,1,1,0]),
  ([0,2,4,6,1,5,3],5,[0,4,2,2,3,1,0]),
  ([0,2,4,6,3,1,5],5,[0,2,3,3,4,1,0]),
  ([0,2,5,1,3,6,4],7,[0,4,5,2,1,1,0]),
  ([0,2,5,1,4,6,3],5,[0,4,3,2,1,1,0]),
  ([0,2,5,3,1,6,4],5,[0,3,4,4,1,1,0]),
  ([0,2,5,3,6,1,4],7,[0,2,3,6,6,1,0]),
  ([0,2,6,3,5,1,4],5,[0,2,2,0,4,1,0]),
  ([0,2,6,4,1,3,5],5,[0,3,3,4,1,1,0]),
  ([0,2,6,4,1,5,3],7,[0,6,6,3,4,1,0]),
  ([0,3,1,4,6,2,5],7,[0,2,5,4,4,1,0]),
  ([0,3,1,5,2,6,4],5,[0,1,4,3,1,1,0]),
  ([0,3,1,6,4,2,5],5,[0,2,3,3,2,1,0]),
  ([0,3,5,1,4,6,2],7,[0,6,3,4,1,1,0]),
  ([0,3,5,1,6,2,4],7,[0,1,2,5,5,1,0]),
  ([0,3,5,1,6,4,2],5,[0,4,2,3,3,1,0]),
  ([0,3,5,2,6,1,4],5,[0,1,2,4,4,1,0]),
  ([0,3,6,1,4,2,5],7,[0,4,4,3,2,1,0]),
  ([0,3,6,1,5,2,4],5,[0,1,1,4,3,1,0]),
  ([0,3,6,2,4,1,5],5,[0,3,3,0,4,1,0]),
  ([0,3,6,2,5,1,4],3,[0,1,1,0,2,1,0]),
  ([0,3,6,4,1,5,2],5,[0,4,4,3,2,1,0]),
  ([0,4,1,3,6,2,5],5,[0,4,1,3,3,1,0]),
  ([0,4,1,5,2,6,3],3,[0,1,2,0,1,1,0]),
  ([0,4,1,5,3,6,2],5,[0,3,2,0,1,1,0]),
  ([0,4,1,6,2,5,3],5,[0,1,4,4,2,1,0]),
  ([0,4,1,6,3,5,2],7,[0,4,3,3,5,1,0]),
  ([0,4,2,5,1,6,3],5,[0,1,3,4,1,1,0]),
  ([0,4,2,6,1,3,5],5,[0,4,3,3,2,1,0]),
  ([0,4,2,6,1,5,3],7,[0,1,5,5,2,1,0]),
  ([0,4,2,6,3,1,5],7,[0,6,4,4,6,1,0]),
  ([0,4,6,1,3,5,2],5,[0,2,2,3,3,1,0]),
  ([0,4,6,2,5,1,3],5,[0,1,1,3,4,1,0]),
  ([0,4,6,3,1,5,2],7,[0,2,2,4,3,1,0]),
  ([0,5,1,3,6,2,4],7,[0,6,1,3,3,1,0]),
  ([0,5,1,3,6,4,2],5,[0,3,2,4,4,1,0]),
  ([0,5,1,4,2,6,3],5,[0,2,3,0,1,1,0]),
  ([0,5,2,4,1,6,3],7,[0,2,4,6,1,1,0]),
  ([0,5,2,4,6,1,3],5,[0,3,1,4,4,1,0]),
  ([0,5,2,6,3,1,4],5,[0,4,2,2,4,1,0]),
  ([0,5,2,6,4,1,3],7,[0,4,2,2,6,1,0]),
  ([0,5,3,1,4,6,2],5,[0,2,2,3,1,1,0]),
  ([0,5,3,1,6,2,4],5,[0,4,3,2,2,1,0]),
  ([0,5,3,1,6,4,2],3,[0,1,1,2,2,1,0]),
  ([0,5,3,6,1,4,2],5,[0,1,3,3,2,1,0])]


set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem all_small : confirm 1 [] && confirm 2 table5 && confirm 3 table7 := by decide +kernel

theorem diverse_short (f : Legal w n) (k : n≤3) (h : w∈words (2*n)) (g : gapFree w=true) :
    diverse w := by
  have u := f.depth
  have t := all_small
  simp only [Bool.and_eq_true] at t
  rcases (show n=1 ∨ n=2 ∨ n=3 by omega) with rfl|rfl|rfl
  · exact confirmed f t.1.1 h g
  · exact confirmed f t.1.2 h g
  exact confirmed f t.2 h g

end
end HardPetal.AffineTest
