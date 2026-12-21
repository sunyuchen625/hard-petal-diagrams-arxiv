import ChanceTail

namespace PetalProbability.Chance
open Finset
open scoped Classical
noncomputable section
variable {m : ℕ}

open HardPetal Chords Shield MedJM PetalumaBridge
variable {p q : P m} {x y z i j : H m} {w : Word}

def same_side (x y i j : H m) := side x.val y.val i.val = side x.val y.val j.val
def blank (p : P m) (x y z : H m) :=
  Match p z x y ∧ ∀ i j, Match p z i j → same_side x y i j

theorem open_side (x y z : H m) : z∈arc x y ↔
    if x.val≤y.val then x.val<z.val ∧ z.val<y.val else x.val<z.val ∨ z.val<y.val := by
  rw [in_arc,difference,difference]
  split_ifs <;> omega

theorem labels (t : Match p z x y) (v : Match p z i j) :
    (i∈(arc x y).erase z ↔ j∈(arc x y).erase z) ↔ same_side x y i j := by
  obtain ⟨_,a,b⟩ := mate_ne v
  have d : x=i → y=j := fun k => p.injective (pair_unique (k ▸ t : Match p z i y) v)
  have e : x=j → y=i := fun k => p.injective (pair_unique (k ▸ t : Match p z j y) (mate_flip v))
  have l : y=i → x=j := fun k => p.injective (pair_unique
    (k ▸ mate_flip t : Match p z i x) v)
  have r : y=j → x=i := fun k => p.injective (pair_unique
    (k ▸ mate_flip t : Match p z j x) (mate_flip v))
  simp only [mem_erase,a.symm,b.symm,ne_eq,not_false_eq_true,true_and,open_side,same_side,
    side,decide_eq_decide]
  simp only [←Fin.val_inj] at d e l r
  split <;> omega

theorem blank_iff : blank p x y z ↔ loose x y z p := by
  constructor
  · exact fun ⟨a,b⟩ => ⟨a,fun _ _ t => (labels a t).mpr (b _ _ t)⟩
  exact fun ⟨a,b⟩ => ⟨a,fun _ _ t => (labels a t).mp (b _ _ t)⟩

theorem reverse (k : blank p x y z) : blank p y x z := by
  refine ⟨mate_flip k.1,fun i j e => ?_⟩
  unfold same_side side
  rw [min_comm,max_comm]
  exact k.2 i j e

theorem tiny (e : blank p x y z) (l : gap x y≤1) :
    ∃ a : Flag m, a.2=x ∧ tip a=y ∧ event a p := by
  have t := mate_ne e.1
  have k := index t.1
  rcases (show gap x y=0 ∨ gap x y=1 by omega) with v|v
  · have b : y=x+1 := by rw [k,v,other,add_comm];rfl
    exact ⟨U x,rfl,b.symm,by rw [b] at e;exact pair_near e.1⟩
  have b : y=x+1+1 := by
    rw [k,v,other,add_comm,add_assoc]
    congr 1
  subst y
  obtain ⟨j,s,_⟩ := even (blank_iff.mp e)
  rw [one_arc] at s
  have a : z=x+1 := by
    by_contra g
    rw [erase_eq_of_notMem (by simp [g]),card_singleton] at s
    omega
  exact ⟨V x,rfl,rfl,by rw [a] at e;exact e.1⟩

theorem short_V (h : event (V x) p) : blank p x (x+1+1) (x+1) := by
  apply blank_iff.mpr
  exact ⟨h,fun i j _ => by simp [one_arc]⟩

end
end PetalProbability.Chance
