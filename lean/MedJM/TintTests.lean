import TintEliminate

namespace HardPetal.Tint
open PetalSmall
noncomputable section

def three : Dye := ⟨21,401,by decide +kernel,by decide +kernel⟩
def five : Dye := ⟨44,67,by decide +kernel,by decide +kernel⟩
def seven : Dye := ⟨36,269,by decide +kernel,by decide +kernel⟩
def eight : Dye := ⟨112,312,by decide +kernel,by decide +kernel⟩

def rejects (d : Dye) (n : ℕ) :=
  ((((List.range n).map (·+1)).permutations'.map (0::·)).filter gapFree).all
    fun p => nonsingular d p && nonsingular d.turn p

def below (d : Dye) (n : ℕ) :=
  nonsingular d [0] && nonsingular d.turn [0] &&
  [2,4,6].all fun i => i+1≥n || rejects d i

theorem below_spec {d : Dye} {n i : ℕ} {p : Word}
    (t : below d n=true) (k : i=2 ∨ i=4 ∨ i=6) (a : p∈words i)
    (b : gapFree p=true) (l : i+1<n) (o : p.length%2=1) : ¬Detect d p := by
  have w := (List.permutations_perm_permutations' ((List.range i).map (·+1))).map (0::·)
  simp only [below,Bool.and_eq_true,List.all_eq_true] at t
  have h := t.2 i (by simp; omega)
  have u : rejects d i=true := by
    simp only [Bool.or_eq_true,decide_eq_true_eq] at h
    exact h.resolve_left (by omega)
  have z := List.all_eq_true.mp u p
    (List.mem_filter.mpr ⟨w.mem_iff.mp a,b⟩)
  simp only [Bool.and_eq_true] at z
  exact not_or.mpr ⟨ruledOut o z.1,ruledOut o z.2⟩

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
theorem below5 : below three 5=true := by decide +kernel
theorem below7 : below five 7=true := by decide +kernel
theorem belowEight : below eight 7=true := by decide +kernel
theorem below9 : below seven 9=true := by decide +kernel

end
end HardPetal.Tint
#print axioms HardPetal.Tint.below9
