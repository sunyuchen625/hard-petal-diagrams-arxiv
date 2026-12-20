import ChordStride
import HardPetal.LinearFamily

/-! The second braid reading in §3. Coordinates are read from the
actual list. A start x identifies its own row through the index of x,
and the next list entry determines the other end of the horizontal. -/
namespace HardPetal.Grid
open Chords

def d (N : Nat) := (N+1)/2
def row (p : Word) (x : Nat) := d p.length * p.idxOf x % p.length
def dest (p : Word) (x : Nat) := (p[(p.idxOf x + 1)%p.length]?).getD 0
def q (N m : Nat) (positive : Bool) := if positive then N-m else m

structure Shape (N s m : Nat) (positive : Bool) : Prop where
  strands : 2≤s
  mult : 1≤m
  eqn : if positive then N=2*(s*m)+1 else N+1=2*(s*m)

variable {N s m x : Nat} {b : Bool}

theorem Shape.bounds (g : Shape N s m b) :
    2≤s ∧ 1≤m ∧ s<N ∧ m<N ∧ 1<d N ∧ d N<N ∧ 2*d N=N+1 ∧ N%2=1 := by
  have hs := g.strands
  have hm := g.mult
  have a := Nat.le_mul_of_pos_right s hm
  have c := Nat.le_mul_of_pos_left m (by omega : 0<s)
  have e := g.eqn
  unfold d
  split at e <;> omega

theorem Shape.product (g : Shape N s m b) : q N m b*s ≡ d N [MOD N] := by
  have k := g.bounds
  have e := g.eqn
  cases b
  · have h : m*s=d N := by rw [Nat.mul_comm]; simp at e; omega
    rw [q,ite_eq_right (by decide),h]
  · simp only [q,ite_true]
    simp only [ite_true] at e
    have z : (N-m)*s = d N+(s-1)*N := by
      rw [Nat.sub_mul,Nat.sub_mul,Nat.one_mul,Nat.mul_comm N s,Nat.mul_comm m s]
      have big := Nat.le_mul_of_pos_left N (by omega : 0<s)
      omega
    exact (show (N-m)*s%N=d N%N by rw [z,Nat.add_mul_mod_self_right])

theorem Shape.inverse (g : Shape N s m b) : q N m b*(2*s) ≡ 1 [MOD N] := by
  have h := g.product.mul_left 2
  rw [←Nat.mul_assoc,Nat.mul_comm 2 (q N m b),Nat.mul_assoc] at h
  have k := g.bounds
  refine h.trans ?_
  rw [show 2*d N=1+N by omega]
  exact Nat.add_mod_right 1 N

theorem Shape.coprime (g : Shape N s m b) : s.Coprime N ∧ (q N m b).Coprime N := by
  refine ⟨Nat.coprime_of_mul_modEq_one (2*q N m b) ?_,Nat.coprime_of_mul_modEq_one _ g.inverse⟩
  rw [show s*(2*q N m b)=q N m b*(2*s) by ac_rfl]
  exact g.inverse

theorem Shape.word (g : Shape N s m b) : IsPetalWord (stride N s) :=
  stride_petal g.bounds.2.2.2.2.2.2.2 g.coprime.1

theorem Shape.index (g : Shape N s m b) (h : x<N) :
    s*(stride N s).idxOf x%N=x := by
  have hx : x<(stride N s).length := by simpa
  have hi := List.idxOf_lt_length_iff.mpr (List.count_pos_iff.mp
    (show 0<List.count x (stride N s) by rw [g.word.2.2 x hx]; decide))
  have z := List.getElem_idxOf hi
  simp only [stride,List.getElem_map,List.getElem_range] at z
  exact z

theorem Shape.end_col (g : Shape N s m b) (h : x<N) :
    dest (stride N s) x=(x+s)%N := by
  have t : 0<(stride N s).length := by rw [stride_length]; omega
  rw [dest,List.getElem?_eq_getElem (Nat.mod_lt _ t),Option.getD_some]
  have step (j : Nat) : s*((j+1)%N)%N=(s*j%N+s)%N := by
    rw [Nat.mod_add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_succ]
  simp only [stride,List.getElem_map,List.getElem_range,List.length_map,List.length_range,step]
  rw [show s*((List.range N).map (fun j => s*j%N)).idxOf x%N=x from g.index h]

theorem Shape.row_eq (g : Shape N s m b) (h : x<N) :
    row (stride N s) x=q N m b*x%N := by
  rw [row,stride_length]
  nth_rw 2 [←g.index h]
  rw [Nat.mul_mod, Nat.mul_mod (q N m b), Nat.mod_mod, ←Nat.mul_mod, ←Nat.mul_mod,
    ←Nat.mul_assoc]
  exact (g.product.mul_right _).symm

theorem Shape.step_row (g : Shape N s m b) (h : x<N) :
    row (stride N s) (dest (stride N s) x)=(row (stride N s) x+d N)%N := by
  rw [g.end_col h,g.row_eq (Nat.mod_lt _ (by omega)),g.row_eq h,
    Nat.mul_mod,Nat.mod_mod,←Nat.mul_mod,Nat.mul_add,Nat.mod_add_mod]
  exact Nat.ModEq.add (Nat.ModEq.refl _) g.product

end HardPetal.Grid
