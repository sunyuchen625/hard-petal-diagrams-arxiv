import Adjacent
import PairFacts
import ReturnReal
namespace PetalProjection
open ReturnGrid
abbrev Plane := ℝ × ℝ
def square (p : XY) : Set Plane := {q | |q.1-(p.1:ℝ)|<1/4 ∧ |q.2-(p.2:ℝ)|<1/4}
def shadow (e : Edge) : Set Plane := {p | coordBetween e.a.x e.b.x p.1 ∧ coordBetween e.a.y e.b.y p.2}
private theorem sameInt {a b : ℤ} {x : ℝ}
    (ha : |x-(a:ℝ)|<1/4) (hb : |x-(b:ℝ)|<1/4) : a=b := by
  rw [abs_lt] at ha hb
  rcases lt_trichotomy a b with h|h|h
  · have hh : (a:ℝ)+1≤b := by exact_mod_cast (show a+1≤b by omega)
    linarith
  · exact h
  · have hh : (b:ℝ)+1≤a := by exact_mod_cast (show b+1≤a by omega)
    linarith
theorem boxesDisjoint {k : ℤ} (hk : 1≤k) (b : Branch) {i j : Tag}
    (hi : valid b (layout k b) i) (hj : valid b (layout k b) j) (hne : i≠j) :
    Disjoint (square (xy (edge b (layout k b) i).a)) (square (xy (edge b (layout k b) j).a)) := by
  apply Set.disjoint_left.mpr
  intro q ha hb
  exact hne ((pairFacts hk b i j hi hj).1 (Prod.ext (sameInt ha.1 hb.1) (sameInt ha.2 hb.2)))
private theorem nearBetween {a b c : ℤ} {x : ℝ} (hx : coordBetween a b x)
    (hn : |x-(c:ℝ)|<1/4) : bt a b c := by
  rw [abs_lt] at hn
  have bound {u v : ℤ} (h₁ : (u:ℝ)≤x) (h₂ : x≤(v:ℝ)) : u≤c ∧ c≤v := by
    constructor
    · by_contra! h
      have hh : (c:ℝ)+1≤u := by exact_mod_cast (show c+1≤u by omega)
      linarith
    · by_contra! h
      have hh : (v:ℝ)+1≤c := by exact_mod_cast (show v+1≤c by omega)
      linarith
  exact hx.elim (fun h=>Or.inl (bound h.1 h.2)) (fun h=>Or.inr (bound h.1 h.2))
private theorem ends {e : Edge} {p : XY} (hx : bt e.a.x e.b.x p.1) (hy : bt e.a.y e.b.y p.2)
    (ha : (e.a.x=e.b.x ∧ e.a.y≠e.b.y) ∨ (e.a.y=e.b.y ∧ e.a.x≠e.b.x))
    (hn : ¬openEdge e p) : p=xy e.a ∨ p=xy e.b := by
  simp [xy,Prod.ext_iff,openEdge,strictBt,bt] at *
  omega
theorem onlyIncident {k : ℤ} (hk : 1≤k) (b : Branch) {i j : Tag}
    (hi : valid b (layout k b) i) (hj : valid b (layout k b) j) {q : Plane}
    (hn : q∈square (xy (edge b (layout k b) i).a)) (he : q∈shadow (edge b (layout k b) j)) :
    j=i ∨ j=prev b (layout k b) i := by
  let l := layout k b
  have hf := pairFacts hk b i j hi hj
  rcases ends (nearBetween he.1 hn.1) (nearBetween he.2 hn.2) (axial hk b j hj).2 hf.2.1 with h|h
  · exact Or.inl (hf.1 h).symm
  · have hj' := neighbors hk b j hj
    have hj'' := (neighbors hk b (next b l j) hj'.2.1).2.2.2.2
    rw [show prev b l (next b l j)=j from hj'.2.2.2.1] at hj''
    have hid := (pairFacts hk b i (next b l j) hi hj'.2.1).1 (h.trans hj'')
    exact Or.inr (by rw [hid]; exact hj'.2.2.2.1.symm)
theorem crossingOutside {k : ℤ} (hk : 1≤k) (b : Branch) {i v h : Tag}
    (hi : valid b (layout k b) i) (hv : valid b (layout k b) v) (_hh : valid b (layout k b) h)
    (hc : crosses (edge b (layout k b) v) (edge b (layout k b) h)) :
    let p := crossesAt (edge b (layout k b) v) (edge b (layout k b) h)
    ((p.1:ℝ),(p.2:ℝ))∉square (xy (edge b (layout k b) i).a) := by
  dsimp only
  intro hm
  let p := crossesAt (edge b (layout k b) v) (edge b (layout k b) h)
  have ex : p=xy (edge b (layout k b) i).a := Prod.ext (sameInt (by simp : |(p.1:ℝ)-(p.1:ℝ)|<1/4) hm.1)
      (sameInt (by simp : |(p.2:ℝ)-(p.2:ℝ)|<1/4) hm.2)
  apply (pairFacts hk b i v hi hv).2.1
  rw [←ex]
  exact Or.inl ⟨hc.1,rfl,hc.2.2.2⟩
end PetalProjection
