import BraidStep

namespace HardPetal.MedJM.Braided
open Chords Block Omega Shield
variable {p q : Word} {s d k i t N : ℕ}

/-- Return to the original, one-based direction to compare with the source. -/
def original (p : Word) : Word := p.reverse.map Nat.succ

def relabel (k y : ℕ) := if y≤k then y else y+1

theorem relabel_shift (k x : ℕ) :
    (shift k x).succ = relabel k x.succ := by
  unfold relabel shift
  split <;> split <;> omega

theorem original_map (k : ℕ) (w : Word) :
    original (w.map (shift k)) = (original w).map (relabel k) := by
  simp only [original,List.map_reverse, List.map_map]
  congr 1
  apply List.map_congr_left
  exact fun x _ => relabel_shift k x

theorem original_append (u v : Word) :
    original (u++v) = original v ++ original u := by
  simp [original]

/-- The operation on reversed words implements precisely the triple in
Lee and Lee, Definition 4.5, including the changes to labels on both sides. -/
theorem definition45 (h : Alternating p d) (a : 2≤k) (b : k≤d) :
    ∃ l r : Word, original p=l++[k]++r ∧
      original (stabilize k p) = l.map (relabel k) ++ [k+1,2*d+3,k] ++
        r.map (relabel k) := by
  have l := h.size
  have e : 2*(k-1)<p.length := by omega
  have v := h.low (k-1) (by omega)
  rw [getElem!_pos p _ e] at v
  let u := p.take (2*(k-1))
  let w := p.drop (2*k-1)
  have f : p.take (2*k-1)=u++[k-1] := by
    rw [show 2*k-1=2*(k-1)+1 by omega,List.take_succ_eq_append_getElem e,v]
  have x : original [k-1]=[k] := by simp [original];omega
  refine ⟨original w,original u,?_,?_⟩
  · have de : p=(u++[k-1])++w := by rw [←f];exact (List.take_append_drop _ _).symm
    conv => lhs; rw [de,original_append,original_append,x]
    rw [List.append_assoc]
  unfold stabilize
  rw [original_append,original_append,original_map,original_map,f,original_append,x]
  change (original w).map _ ++ (_ ++ _) = _
  simp [original,l,relabel]

/-- The original seed has low and high subsequences in descending order. -/
theorem remark44 (a : 2≤s) :
    (∀ i, i≤s → (original (seed s))[2*i]! = s+1-i) ∧
    (∀ i, i<s → (original (seed s))[2*i+1]! = 2*s+1-i) := by
  have l := (seed_alternates a).size
  have j : (original (seed s)).length=2*s+1 := by simp [original,l]
  constructor <;> intro i hi <;> rw [getElem!_pos _ _ (by omega)] <;>
    simp only [original,List.getElem_map,List.getElem_reverse,seed,List.getElem_range,
      List.length_map,List.length_range,entry] <;>
    split <;> omega

end HardPetal.MedJM.Braided
