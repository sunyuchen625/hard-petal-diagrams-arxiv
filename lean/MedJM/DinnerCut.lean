import ChanceLimit

namespace PetalProbability.Dinner
open Finset Chance
open scoped Classical
noncomputable section
variable {m : ℕ}

abbrev M (m : ℕ) := 2*m+4
abbrev J (m : ℕ) := Fin (M m)

def chart (b : H m) : Option (J m) ≃ H m :=
  (finSuccEquiv (M m)).symm.trans (Equiv.addLeft b)

def deleted (p : P m) (x i : H m) : J m :=
  ((chart (p x)).symm (p i)).getD 0

def translate (b : H m) (s : J m) :=
  (chart b).symm.trans ((Equiv.optionCongr (Equiv.addRight s)).trans (chart b))

def turn (x : H m) (s : J m) (p : P m) : P m := p.trans (translate (p x) s)

variable {x y i j : H m} {s u v : J m} {p : P m}

@[simp] theorem hole (b : H m) : chart b none=b := by simp [chart]
theorem slot (b : H m) (u : J m) : chart b (some u)=b+u.succ := by simp [chart]

theorem place (h : i≠x) : chart (p x) (some (deleted p x i))=p i := by
  obtain ⟨r,g⟩ := (chart (p x)).surjective (p i)
  cases r with
  | none =>
    rw [hole] at g
    exact (h (p.injective g.symm)).elim
  | some r =>
    have e := (chart (p x)).symm_apply_eq.mpr g.symm
    simp only [deleted,e,Option.getD_some,g]

theorem inject (p : P m) (a : i≠x) (b : j≠x) (g : deleted p x i=deleted p x j) : i=j :=
  p.injective ((place a).symm.trans (by rw [g,place b]))

theorem tr_at (b : H m) (s : J m) (i : Option (J m)) :
    translate b s (chart b i)=chart b (i.map (·+s)) := by simp [translate]

theorem center (x : H m) (s : J m) (p : P m) : turn x s p x=p x := by
  have t := tr_at (p x) s none
  simp only [hole,Option.map_none] at t
  exact t

theorem rotated (s : J m) (p : P m) (a : i≠x) :
    turn x s p i=chart (p x) (some (deleted p x i+s)) := by
  change translate (p x) s (p i)=_
  exact ((congrArg (translate (p x) s) (place a).symm).trans (tr_at _ _ _))

theorem undo (x : H m) (s : J m) (p : P m) : turn x (-s) (turn x s p)=p := by
  ext i
  change (translate (turn x s p x) (-s) (translate (p x) s (p i))).val=(p i).val
  rw [center]
  obtain ⟨r,t⟩ := (chart (p x)).surjective (p i)
  rw [←t,tr_at,tr_at]
  cases r <;> simp

def shuffle (x : H m) (s : J m) : Equiv.Perm (P m) :=
  ⟨turn x s,turn x (-s),undo x s,fun p => by simpa using undo x (-s) p⟩

theorem zero_ne (u : J m) : u+1≠u :=
  fun h => (show (1:J m)≠0 by intro a;have := congrArg Fin.val a; simp [M] at this)
    (add_left_cancel (h.trans (add_zero u).symm))

theorem two_ne (u : J m) : u+1+1≠u := by
  intro h
  rw [add_assoc] at h
  have e := congrArg Fin.val (add_left_cancel (h.trans (add_zero _).symm))
  rw [Fin.val_add] at e
  simp [M] at e
  rw [Nat.mod_eq_of_lt (by omega)] at e;omega

end
end PetalProbability.Dinner
