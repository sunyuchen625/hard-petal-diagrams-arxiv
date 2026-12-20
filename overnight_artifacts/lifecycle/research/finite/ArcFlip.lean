import FiniteEstimates

/-! A deterministic reversal of slots 1 through d. The two boundary
edges are counted separately. The final edge wraps to slot zero. -/
namespace PetalProbability.Switch
open Finset
open scoped Classical
variable {m : ℕ} {d i : Height m}

def last (m : ℕ) : Height m := Fin.last (2*m+4)

theorem last_val (m : ℕ) : (last m).val=2*m+4 := rfl
theorem last_next (m : ℕ) : last m+1=0 := by
  apply Fin.ext
  simp [last]

theorem idx (m : ℕ) : (1:Height m)≠0 ∧ last m≠0 ∧ (1:Height m)≠last m := by
  simp only [Ne,← Fin.val_inj,Fin.val_zero,Fin.val_one,last_val]
  omega

theorem two (x : Height m) : x+1+1≠x := by
  intro h
  rw [add_assoc] at h
  have e : (1:Height m)+1=0 := add_left_cancel (h.trans (add_zero _).symm)
  have u:= congrArg Fin.val e
  rw [Fin.val_add_one,ite_eq_right (show (1:Height m)≠Fin.last (2*m+4) from (idx m).2.2),
    Fin.val_one,Fin.val_zero] at u
  omega

def flipAt (r : ℕ) (b : r<2*m+5) (i : Height m) : Height m :=
  if h : 0 < i.val ∧ i.val≤r then ⟨r+1-i.val,by omega⟩ else i

theorem flipAt_val (r : ℕ) (b : r<2*m+5) (i : Height m) :
    (flipAt r b i).val = if 0 < i.val ∧ i.val≤r then r+1-i.val else i.val := by
  unfold flipAt; split <;> rfl

def flip (r : ℕ) (b : r<2*m+5) : Equiv.Perm (Height m) :=
  Function.Involutive.toPerm (flipAt r b) (by
    intro i
    apply Fin.ext
    simp only [flipAt_val]
    split_ifs <;> omega)

theorem flip_val (r : ℕ) (b : r<2*m+5) (i : Height m) :
    (flip r b i).val = if 0 < i.val ∧ i.val≤r then r+1-i.val else i.val := flipAt_val r b i

def rev (d : Height m) : Equiv.Perm (Height m) := flip d.val d.isLt
def edges (d : Height m) : Equiv.Perm (Height m) := flip (d.val-1) (by have:=d.isLt; omega)
def turn (p : Cycle m) (d : Height m) : Cycle m := (rev d).trans p

theorem turn_twice (p : Cycle m) (d : Height m) : turn (turn p d) d=p := by
  apply Equiv.ext
  intro i
  change p (rev d (rev d i))=p i
  rw [show rev d (rev d i)=i from (rev d).symm_apply_apply i]

theorem rev_zero (d : Height m) : rev d 0=0 := by
  apply Fin.ext; simp [rev,flip_val]

theorem rev_one (h : d≠0) : rev d 1=d := by
  have hd : d.val≠0 := fun e => h (Fin.ext e)
  apply Fin.ext; simp [rev,flip_val,show 1≤d.val by omega]

theorem rev_end (h : d≠0) : rev d d=1 := by
  have hd : d.val≠0 := fun e => h (Fin.ext e)
  apply Fin.ext; simp only [rev,flip_val,Fin.val_one]; split <;> omega

theorem rev_next (d : Height m) : rev d (d+1)=d+1 := by
  apply Fin.ext
  simp only [rev,flip_val,Fin.val_add_one]
  split_ifs <;> omega

theorem edges_zero (d : Height m) : edges d 0=0 := by
  apply Fin.ext; simp [edges,flip_val]

theorem edges_end (d : Height m) : edges d d=d := by
  apply Fin.ext; simp only [edges,flip_val]; split <;> omega

theorem edge_map (a : i≠0) (b : i≠d) :
    (rev d i=edges d i ∧ rev d (i+1)=edges d i+1) ∨
    (rev d i=edges d i+1 ∧ rev d (i+1)=edges d i) := by
  have ia : i.val≠0 := fun e => a (Fin.ext e)
  have ib : i.val≠d.val := fun e => b (Fin.ext e)
  have dl:=d.isLt
  have il:=i.isLt
  by_cases k : i.val<d.val
  · right
    have e : (edges d i).val=d.val-i.val := by
      simp only [edges,flip_val]; split <;> omega
    have g : edges d i≠Fin.last (2*m+4) := by
      intro f; rw [f,Fin.val_last] at e; omega
    have f : i≠Fin.last (2*m+4) := by intro t; rw [t,Fin.val_last] at k; omega
    constructor <;> apply Fin.ext <;>
      simp only [rev,flip_val,Fin.val_add_one,ite_eq_right g,ite_eq_right f,e] <;>
      split_ifs <;> omega
  · left
    have e : edges d i=i := by
      apply Fin.ext; simp only [edges,flip_val]; split <;> omega
    rw [e]
    constructor <;> apply Fin.ext <;> simp only [rev,flip_val,Fin.val_add_one] <;>
      split_ifs <;> omega

end PetalProbability.Switch
#print axioms PetalProbability.Switch.edge_map
