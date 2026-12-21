import StarPrevious

namespace HardPetal.Petal.Fill.Star
open AmbientTriangle Vertical Warp Set Board Roof Cut
noncomputable section
variable {n i j k : ℕ} {d : Labels} {A B C X : V} {K U D : Set V}
  {a b x z r t s u : ℝ} {P Q T : Petal.Plane}

open Space
variable {p q w : Word}

/-- A drawing read from its polygonal boundary. Neither validity of the
word nor a path to any representative is required. -/
def Reads (w : Word) (K : Set V) :=
  (w=[0] ∧ SimpleLoop K) ∨ ∃ n, ∃ p : Raw n K, p.word=w

theorem include_draws (a : Draws w K) : Reads w K := by
  obtain ⟨g,z⟩ := a
  split at z
  · rename_i h
    refine .inl ⟨?_,of_loop z⟩
    obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp h
    have := g.mem_lt (x:=i) (by simp)
    exact by simp at this; simp [this]
  rename_i h
  obtain ⟨t⟩ := z
  obtain ⟨k,v⟩ := Petal.size g h
  have b : Row (2*(w.length/2)+1) (heights w) := by
    rw [←v];exact row_height g
  refine .inr ⟨_,input t.toPicture k (t.order.row b),?_⟩
  rw [same_reading]
  exact read_back v g t

theorem canonical (g : IsPetalWord w) : Reads w (Petal.curve w) :=
  include_draws (model g)

theorem Reads.valid (a : Reads w K) : IsPetalWord w := by
  rcases a with ⟨rfl,_⟩|⟨_,p,rfl⟩
  · exact Board.least_one.1
  exact p.valid

theorem Reads.poly (a : Reads w K) : Poly K := by
  rcases a with ⟨_,h⟩|⟨_,p,_⟩
  · exact h.poly
  exact p.poly

theorem Reads.iso (a : Reads w K) : Iso K (Petal.curve w) := by
  rcases a with ⟨rfl,h⟩|⟨_,p,rfl⟩
  · exact h.reduce.trans square.reduce.symm
  exact p.normalize

theorem Reads.knot (a : Reads w K) : Knot K :=
  a.iso.symm.knot (realization a.valid).1

theorem Reads.spherical (a : Reads w K) : Spherical K (Petal.curve w) :=
  realized (compact_poly a.poly) a.iso

theorem Reads.presented (a : Reads w K) : Presented K :=
  ⟨compact_poly a.poly,_,a.valid,a.spherical⟩

theorem same_word (a : Reads w K) (b : Reads w D) :
    Iso K D ∧ Spherical K D := by
  have u := a.iso.trans b.iso.symm
  exact ⟨u,realized (compact_poly a.poly) u⟩

theorem same_knot (a : Reads p K) (b : Reads q D) :
    Spherical K D ↔ related p q := by
  have k := compact_poly a.poly
  have l := compact_poly b.poly
  exact ⟨fun t => (a.spherical.symm.trans t (compact _) k l).trans b.spherical (compact _) l
      (compact _),
    fun t => (a.spherical.trans t k (compact _) (compact _)).trans b.spherical.symm k (compact _) l⟩

theorem invariant (a : Reads p K) (b : Reads q D) (t : Trail.Path p q) :
    Iso K D ∧ Spherical K D := by
  have u := a.iso.trans ((Petal.path a.valid t.bounded).1.trans b.iso.symm)
  exact ⟨u,realized (compact_poly a.poly) u⟩


end
end HardPetal.Petal.Fill.Star
