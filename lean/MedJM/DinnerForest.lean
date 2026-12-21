import DinnerSlots

namespace PetalProbability.Dinner
open Finset Chance
open scoped Classical
noncomputable section
variable {m : ℕ}

abbrev Edge (m : ℕ) := H m × H m
abbrev Graph (m : ℕ) := Finset (Edge m)
def joins (p : P m) (e : Edge m) := near (p e.1) (p e.2)
def contains (T : Graph m) (p : P m) := ∀ e∈T, joins p e
def weight (T : Graph m) := Pr (contains T)

def simple (T : Graph m) := ∀ e ∈ T, e.1≠e.2 ∧ e.swap∉T
def meets (e : Edge m) (x : H m) := e.1=x ∨ e.2=x
def free (T : Graph m) (x : H m) := ∀ e ∈ T, ¬meets e x
def degree (T : Graph m) (x : H m) := (T.filter fun e => meets e x).card

def key (p : P m) (x : H m) (e : Edge m) :=
  -first (deleted p x e.1) (deleted p x e.2)
def residual (T : Graph m) (p : P m) (x : H m) :=
  ∀ e∈T, linked (deleted p x e.1) (deleted p x e.2)

variable {p : P m} {s : J m} {x y : H m} {T : Graph m} {e f : Edge m}

theorem key_inj (g : simple T) (a : free T x) (l : residual T p x) :
    Set.InjOn (key p x) ↑T := by
  intro e b f c v
  obtain ⟨i,j⟩ := not_or.mp (a e b)
  obtain ⟨k,t⟩ := not_or.mp (a f c)
  rcases sharing (l e b) (l f c) (neg_injective v) with ⟨u,w⟩|⟨u,w⟩
  · exact Prod.ext (inject p i k u) (inject p j t w)
  have q : e.swap=f := Prod.ext (inject p j k w) (inject p i t u)
  exact ((g e b).2 (q.symm ▸ c)).elim

theorem preserving (a : free T x) (p : P m) (s : J m) :
    contains T (turn x s p) ↔ residual T p x ∧ s∉T.image (key p x) := by
  have e (i) (b : i∈T) :
      joins (turn x s p) i ↔ linked (deleted p x i.1) (deleted p x i.2) ∧ s≠key p x i := by
    obtain ⟨u,v⟩ := not_or.mp (a i b)
    rw [joins,rotated s _ u,rotated s _ v,consecutive,key]
  constructor
  · intro g
    refine ⟨fun i b => ((e i b).mp (g i b)).1,?_⟩
    intro k
    obtain ⟨i,b,w⟩ := mem_image.mp k
    exact ((e i b).mp (g i b)).2 w.symm
  rintro ⟨l,k⟩ i b
  exact (e i b).mpr ⟨l i b,fun q => k (mem_image.mpr ⟨i,b,q.symm⟩)⟩

theorem near_key (a : free T x) (l : residual T p x) (u : e∈T) (d : y≠x) :
    beside (deleted p x y) (key p x e) ↔ meets e y := by
  obtain ⟨i,j⟩ := not_or.mp (a e u)
  have iff (r : H m) (k : r≠x) :
      deleted p x y=deleted p x r ↔ r=y :=
    ⟨fun h => (inject p d k h).symm,by rintro rfl;rfl⟩
  rw [meets,←iff _ i,←iff _ j,key,beside,neg_inj,neg_inj,
    eq_comm (b:=deleted p x y),eq_comm (b:=deleted p x y+1),←eq_sub_iff_add_eq]
  rcases before (l e u) with ⟨v,w⟩|⟨v,w⟩
  · rw [←w,←v.trans (congrArg (·-1) w.symm)]
    exact or_comm
  rw [←v,←w.trans (congrArg (·-1) v.symm)]

end
end PetalProbability.Dinner
