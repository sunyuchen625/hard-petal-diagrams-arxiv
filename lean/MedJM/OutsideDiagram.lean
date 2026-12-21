import OutsideAcross

namespace HardPetal.Petal.Fill.Outside
open AmbientTriangle Vertical Warp Set Board Roof Cut Petal.Fill.Star Topology Filter
noncomputable section
variable {n i j k : ℕ} {d : Labels} {A B C X : V} {K U D : Set V}
  {a b z r t s u : ℝ} {P Q T : Petal.Plane} {O F G : Plane}

def lobe (O : Plane) (A B : V) (U : Set V) :=
  loop O (view A) (view B) (view '' U)

def Unnested (n : ℕ) (O : Plane) (A B : ℕ → V) (U : ℕ → Set V) :=
  ∀ i<2*n+1, ∀ j<2*n+1, i≠j →
    ∀ P∈lobe O (A j) (B j) (U j), P≠O → exterior (lobe O (A i) (B i) (U i)) P

/-- A polygonal drawing with a transverse multiple point. No cyclic
ordering of the lines in the plane and no preferred direction of travel
are specified. Only consecutive visits along the polygon are indexed. -/
structure Drawing (n : ℕ) (K : Set V) where
  count : 1≤n
  center : Plane
  height : Labels
  distinct : Row (2*n+1) height
  left : ℕ → V
  right : ℕ → V
  straight : ∀ i<2*n+1, ∃ c : ℝ, 0<c ∧
    direction center right i=(-c) • direction center left ((i+1)%(2*n+1))
  transverse : ∀ i<2*n+1, ∀ j<2*n+1, i≠j →
    det (direction center left i) (direction center left j) ≠ 0
  outer : ℕ → Set V
  simple : ∀ i<2*n+1, Plain (left i) (right i) (outer i)
  apart : ∀ i<2*n+1, ∀ j<2*n+1, i≠j → Disjoint (view '' outer i) (view '' outer j)
  touch : ∀ i<2*n+1, Seam (outer i) (strokes n center height left right) {left i,right i}
  trace : K=strokes n center height left right ∪ ⋃ i∈slots (2*n+1), outer i
  clear : Unnested n center left right outer

theorem advance (_a : i<2*n+1) : (i+1)%(2*n+1)<2*n+1 := Nat.mod_lt _ (by omega)

theorem different (h : 1≤n) (a : i<2*n+1) : i≠(i+1)%(2*n+1) := by
  rcases (show i+1≤2*n+1 by omega).eq_or_lt with g|g
  · rw [g,Nat.mod_self];omega
  rw [Nat.mod_eq_of_lt g];omega

namespace Drawing
variable (p : Drawing n K)

abbrev L := direction p.center p.left
abbrev R := direction p.center p.right
abbrev petal (i : ℕ) := lobe p.center (p.left i) (p.right i) (p.outer i)

theorem independent (h : i<2*n+1) (l : j<2*n+1) (g : (i+1)%(2*n+1)≠j) :
    det (p.R i) (p.L j)≠0 := by
  obtain ⟨c,a,e⟩ := p.straight i h
  change p.R i=(-c) • p.L _ at e
  rw [e,show det ((-c) • p.L ((i+1)%(2*n+1))) (p.L j)=
    -c * det (p.L ((i+1)%(2*n+1))) (p.L j) by simp [det];ring]
  exact mul_ne_zero (neg_ne_zero.mpr a.ne') (p.transverse _ (advance h) _ l g)

theorem turn (h : i<2*n+1) : det (p.L i) (p.R i)≠0 := by
  rw [det_swap]
  exact neg_ne_zero.mpr (p.independent h h (different p.count h).symm)

theorem left_ne (h : i<2*n+1) : p.L i≠0 := by
  intro g
  apply p.turn h
  simp [g,det]

theorem right_ne (h : i<2*n+1) : p.R i≠0 := by
  intro g
  apply p.turn h
  simp [g,det]

theorem misses (h : i<2*n+1) : p.center∉view '' p.outer i := by
  rintro ⟨W,k,e⟩
  have b : over p.center (p.height i)∈strokes n p.center p.height p.left p.right :=
    mem_iUnion₂.mpr ⟨_,h,.inl (left_mem_segment ..)⟩
  have j := (p.touch i h W k _ b e).2
  rcases (show W=p.left i ∨ W=p.right i from j) with rfl|rfl
  · exact p.left_ne h (sub_eq_zero.mpr e)
  exact p.right_ne h (sub_eq_zero.mpr e)

end Drawing

end
end HardPetal.Petal.Fill.Outside
