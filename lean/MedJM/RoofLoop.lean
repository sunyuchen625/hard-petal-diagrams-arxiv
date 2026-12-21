import RoofSweep

namespace HardPetal.Petal.Fill.Roof
open AmbientTriangle Vertical Warp Set Board PetalProjection
noncomputable section
variable {A B C X Y Z : V} {F U D E : Set V} {x y z r t : ℝ}

/-- Cut the simple closed polygon at the two ends of any one edge.
It is specified entirely by its boundary. -/
def SimpleLoop (K : Set V) :=
  ∃ A B U, Plain A B U ∧ Seam U (arc A B) {A,B} ∧ K = arc A B ∪ U

variable {K : Set V}

theorem SimpleLoop.poly (h : SimpleLoop K) : Poly K := by
  obtain ⟨_,_,_,c,_,rfl⟩ := h
  exact .join (.line ..) c.poly

theorem SimpleLoop.single (h : SimpleLoop K) : InjOn view K := by
  obtain ⟨_,_,_,c,m,rfl⟩ := h
  rw [union_comm]
  exact join_graph c.single (line_graph c.different) (fun p a q b e => (m p a q b e).1)

theorem SimpleLoop.reduce (h : SimpleLoop K) : Iso K unit := by
  obtain ⟨A,B,U,c,m,rfl⟩ := h
  have f : Fits U (arc A B) := fun p a q b e => (m p a q b e).1
  obtain ⟨X,w⟩ := summit c (.line ..) f (fun _ a _ b => line_graph c.different a b)
  have t := lift w.chain w.internal (.line ..) (free w.external m)
  rw [←union_assoc,show arc X B=arc B X from segment_symm ..] at t
  exact t.trans (to_unit w.triangle)

theorem of_loop (h : Loop K) : SimpleLoop K := by
  obtain ⟨A,B,U,D,c,l,rfl⟩ := h
  refine ⟨A,B,U,of_cap c,?_,rfl⟩
  have k := c.single
  have a := c.chain
  have b := c.base
  intro p s q t g
  have e := k (a s) (b t) g
  subst q
  refine ⟨rfl,?_⟩
  cases c with
  | edge => contradiction
  | @node _ _ C _ _ _ _ m r z _ i j =>
    rcases s with s|s
    · exact .inl (common m t (i p (r.chain s) p (tri_edge _ _ _ t) rfl).2)
    have g := (j p (z.chain s) p (tri_edge _ _ _ t) rfl).2
    have w : area B A C≠0 := by unfold area at *;intro eq;apply m;linarith
    rw [arc,segment_symm] at t g
    exact .inr (common w t g)


end
end HardPetal.Petal.Fill.Roof
