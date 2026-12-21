import FrequencyPopulation
import HardPetal.Lanes.Action

namespace PetalProbability.Frequency
open Finset Chance Dinner Events PetalumaBridge
open scoped Classical
noncomputable section
variable {m : ℕ}

open HardPetal Chords Block Omega
variable {p q u v : Word} {i j k r s : ℕ}
open HardPetal.Lanes HardPetal.FigureEight

private theorem normalize_cyclic {u q : Word} (hu : IsPetalWord u) (first : u.head? = some 0)
    (hc : CyclicEq u q) : fromZero q = u := by
  obtain ⟨k, rfl⟩ := hc
  have hv := hu.rotPos k
  have zeroMem := hv.perm_range.mem_iff.mpr (List.mem_range.mpr hv.2.1 : 0 ∈ List.range _)
  let j := (rotPos k u).idxOf 0
  have hj : j < (rotPos k u).length := List.idxOf_lt_length_of_mem zeroMem
  have hz : (rotPos k u)[j] = 0 := List.getElem_idxOf hj
  rw [rotPos_getElem hu.2.1] at hz
  have hi := hu.nodup.idxOf_getElem ((j + k) % u.length) (Nat.mod_lt _ hu.2.1)
  rw [hz] at hi
  have hzero : u.idxOf 0 = 0 := by
    obtain ⟨xs, rfl⟩ := List.head?_eq_some_iff.mp first
    simp
  change rotPos j (rotPos k u) = u
  rw [rotPos_add, ← rotPos_mod, ← hi, hzero, rotPos_zero]

def tint (N r : ℕ) (w : Word) := w.map fun x => (x+r)%N
def centered (N r : ℕ) (w : Word) := fromZero (tint N r w)

theorem story (v : anchored m p) (r : ℕ) :
    anchored m (centered (n m) r p) ∧ Recut p (centered (n m) r p) := by
  have k : Recut p (tint (n m) r p) := by
    unfold tint;rw [←v.2.1];exact shift_recut v.1 r
  have t := k.petal v.1
  have e : Recut p (centered (n m) r p) := .cut k ⟨_,rfl⟩
  refine ⟨⟨e.petal v.1,e.length.trans v.2.1,?_⟩,e⟩
  let w := tint (n m) r p
  have l : w.idxOf 0<w.length := List.idxOf_lt_length_of_mem
    (t.perm_range.mem_iff.mpr (List.mem_range.mpr t.2.1))
  have a : 0<(rotPos (w.idxOf 0) w).length := by rw [rotPos_length];omega
  rw [centered,fromZero,List.head?_eq_getElem?,List.getElem?_eq_getElem a,
    rotPos_getElem t.2.1,Nat.zero_add]
  change some (w[w.idxOf 0 % w.length]'(Nat.mod_lt _ t.2.1))=some 0
  simp only [Nat.mod_eq_of_lt l,List.getElem_idxOf l]

theorem zero_center (v : anchored m p) : centered (n m) 0 p=p := by
  have a : tint (n m) 0 p=p := by
    unfold tint
    rw [List.map_congr_left (g:=id) (by
      intro i h
      simp [Nat.mod_eq_of_lt ((v.1.mem_lt h).trans_eq v.2.1)]),List.map_id]
  rw [centered,a]
  exact normalize_cyclic v.1 v.2.2 (cyclicEq_refl _)

theorem tint_add (N a b : ℕ) (w : Word) :
    tint N a (tint N b w)=tint N (b+a) w := by
  simp only [tint,List.map_map,Function.comp_def,Nat.mod_add_mod,Nat.add_assoc]

theorem tint_mod {a b N : ℕ} (h : a%N=b%N) (w : Word) :
    tint N a w=tint N b w := by
  apply List.map_congr_left
  intro i _
  rw [←Nat.add_mod_mod,←Nat.add_mod_mod i b,h]


theorem collide (g : anchored m q) (h : s<n m)
    (e : centered (n m) r p=centered (n m) s q) :
    centered (n m) ((r+(n m-s))%n m) p=q := by
  have c : CyclicEq (tint (n m) s q) (tint (n m) r p) := by
    have a : CyclicEq (tint (n m) r p) (centered (n m) r p) := ⟨_,rfl⟩
    rw [e] at a
    exact cyclicEq_trans ⟨_,rfl⟩ (cyclicEq_symm a)
  have t : CyclicEq (tint (n m) (n m-s) (tint (n m) s q))
      (tint (n m) (n m-s) (tint (n m) r p)) := map_cut _ c
  rw [tint_add,tint_add,Nat.add_sub_of_le h.le] at t
  have a : tint (n m) (n m) q=q := by
    unfold tint
    rw [List.map_congr_left (g:=id) (by
      intro i v
      simp [Nat.add_mod_right,Nat.mod_eq_of_lt ((g.1.mem_lt v).trans_eq g.2.1)]),List.map_id]
  rw [a,←tint_mod (Nat.mod_mod (r+(n m-s)) (n m))] at t
  exact normalize_cyclic g.1 g.2.2 t

def Principal (N w : ℕ) (skip : Prop) (p : Word) :=
  ∀ j, 0<j → j≤w → earlier p (centered N j p) ∨ (skip ∧ p=centered N j p)

theorem separate {w : ℕ} {a b : Prop} (h : w=0 ∨ w=n m-1)
    (g : anchored m p) (d : anchored m q)
    (u : Principal (n m) w a p) (v : Principal (n m) w b q)
    (l : r≤w) (z : s≤w) (ar : a → r=0) (bs : b → s=0)
    (e : centered (n m) r p=centered (n m) s q) : p=q ∧ r=s := by
  have y : 0<n m := by unfold n;omega
  have x := collide d (by omega) e
  rcases eq_or_ne r s with rfl|f
  · rw [Nat.add_sub_of_le (show r≤n m by omega),Nat.mod_self,zero_center g] at x
    exact ⟨x,rfl⟩
  have i (c d : ℕ) (j : c≤w) (k : d≤w) (t : c≠d) :
      0<(c+(n m-d))%n m ∧ (c+(n m-d))%n m≤w := by
    rcases lt_or_gt_of_ne t with t|t
    · rw [Nat.mod_eq_of_lt (by omega)];omega
    · rw [Nat.mod_eq_sub_mod (by omega : n m ≤ c+(n m-d)),Nat.mod_eq_of_lt (by omega)];omega
  have p₁ := i _ _ l z f
  have p₂ := i _ _ z l f.symm
  have b₁ := u _ p₁.1 p₁.2
  have b₂ := v _ p₂.1 p₂.2
  rw [x] at b₁
  rw [collide g (by omega) e.symm] at b₂
  rcases b₁ with j|⟨k,rfl⟩
  · rcases b₂ with m|⟨_,rfl⟩
    · exact (earlier_irrefl _ (earlier_trans j m)).elim
    · exact (earlier_irrefl _ j).elim
  rcases b₂ with m|⟨a,_⟩
  · exact (earlier_irrefl _ m).elim
  exact ⟨rfl,(ar k).trans (bs a).symm⟩

end
end PetalProbability.Frequency
