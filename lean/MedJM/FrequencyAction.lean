import FrequencyEnabled

namespace PetalProbability.Frequency
open HardPetal Chords Block Omega Lanes FigureEight
variable {m u i j k a b d r : ℕ} {p q w v : Word} {t : Table}


def succDig (u n : ℕ) (x : Dig) := pick (eqN u (plusBit u x) (digit u n)) [] (plusBit u x)

def swapDig (u : ℕ) (a b c d x : Dig) :=
  pick (eqN u x a) b (pick (eqN u x b) a (pick (eqN u x c) d (pick (eqN u x d) c x)))

def key (h : Hint) (i : ℕ) := (num i h.a,num i h.b)

def action (u : ℕ) (P : Matrix) (h : Hint) :=
  P.map (swapDig u h.a (succDig u P.length h.a) h.b (succDig u P.length h.b))

theorem succ_ok (s : on u i) (n : ℕ) (x : Dig) :
    num i (succDig u n x)=inc n (num i x) := by
  rw [succDig,if_pick (on_eqN s _ _),num_plus,bit_true s,num_digit s,num,inc]

theorem swap_ok (s : on u i) (a b c d x : Dig) :
    num i (swapDig u a b c d x)=sw (num i a) (num i b) (num i c) (num i d) (num i x) := by
  simp only [swapDig,if_pick (on_eqN s _ _),sw]

theorem action_ok (s : on u i) (P : Matrix) (h : Hint) :
    row i (action u P h)=(row i P).map (changeAt P.length (key h i)) := by
  simp only [action,row,List.map_map,Function.comp_def,swap_ok s,succ_ok s,key,changeAt]

def minusMod (u n : ℕ) (r x : Dig) :=
  pick (less x r) (minus (digit u n) (minus r x)) (minus x r)

theorem minus_ok {n : ℕ} (s : on u i) (r x : Dig) (a : num i x<n) (b : num i r<n) :
    num i (minusMod u n r x)=(num i x+(n-num i r))%n := by
  rw [minusMod,if_pick (on_less _ _)]
  split
  · rw [num_minus,num_digit s,num_minus,Nat.mod_eq_of_lt (by omega)]
    omega
  rw [num_minus,Nat.mod_eq_sub_mod (by omega : n≤num i x+(n-num i r)),Nat.mod_eq_of_lt (by omega)]
  omega

def recenter (u : ℕ) (P : Matrix) (j : Dig) :=
  let Q := swivel P j 1
  Q.map (minusMod u P.length (Q.headD []))

theorem rebase {P : Matrix} (s : on u i) (j : Dig) (h : IsPetalWord (row i P)) :
    Recut (row i P) (row i (recenter u P j)) := by
  let Q := swivel P j 1
  have z : Recut (row i P) (row i Q) := .cut (.refl _) ⟨_,(row_swivel _ _ _).symm⟩
  have a := z.petal h
  have l : (row i Q).length=P.length := z.length.trans (row_len P)
  have b : num i (Q.headD [])<P.length := by
    have v := a.2.1
    cases e : Q with
    | nil => rw [e] at v;contradiction
    | cons y q =>
      rw [←l]
      apply a.mem_lt
      rw [e];exact List.mem_cons_self
  have e : row i (recenter u P j)=(row i Q).map fun x => (x+(P.length-num i (Q.headD [])))%(row i Q).length := by
    change ((Q.map _).map (num i)) = _
    rw [l,row,List.map_map,List.map_map]
    apply List.map_congr_left
    intro x hx
    have v := a.mem_lt (List.mem_map_of_mem (f:=num i) hx)
    exact minus_ok s _ _ (v.trans_eq l) b
  rw [e]
  exact compose z (shift_recut a _)

end PetalProbability.Frequency
