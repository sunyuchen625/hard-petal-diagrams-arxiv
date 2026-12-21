import StarTransport

namespace HardPetal.Petal.Fill.Star
open AmbientTriangle Vertical Warp Set Board Roof Cut
noncomputable section
variable {n i j k : ℕ} {d : Labels} {A B C X : V} {K U D : Set V}
  {a b x z r t s u : ℝ} {P Q T : Petal.Plane}

namespace Raw
variable (p : Raw n K) {m : Axes}

open Space

theorem spherical : Spherical K (Petal.curve p.word) :=
  realized (compact_poly p.poly) p.normalize

theorem center_set :
    {x∈K | view x=p.center}=range (fun i : Fin (2*n+1) => over p.center (p.height i)) := by
  obtain ⟨m,h⟩ := p.exists_chart
  have k := (p.boundary h).central
  ext x;constructor
  · rintro ⟨u,e⟩
    have v : proj n (m.chart n p.center x)=0 := by simp [Axes.effect,e,Axes.act]
    obtain ⟨i,f⟩ := (Set.ext_iff.mp k _).mp ⟨mem_image_of_mem _ u,v⟩
    have a : p.height i=x.2.1 := by
      rw [Axes.apply] at f
      exact congrArg (fun z : V => z.2.1) f
    exact ⟨i,Prod.ext (congrArg Prod.snd e).symm (Prod.ext a (congrArg Prod.fst e).symm)⟩
  rintro ⟨i,rfl⟩
  have w : over p.center (p.height i)∈K :=
    (Set.ext_iff.mp p.trace _).mpr (.inl (mem_iUnion₂.mpr
      ⟨i,i.isLt,.inl (left_mem_segment ..)⟩))
  exact ⟨w,rfl⟩

theorem unique (u : A∈K) (v : B∈K) (e : view A=view B) (f : view A ≠ p.center) : A=B := by
  obtain ⟨m,h⟩ := p.exists_chart
  have a : view (m.chart n p.center A)=view (m.chart n p.center B) := by
    rw [m.apply,m.apply,e];rfl
  have b : proj n (m.chart n p.center A)≠0 := by
    rw [m.effect]
    intro g
    have k : m.act (view A-p.center)=m.act 0 := by rw [g];simp [Axes.act];rfl
    exact f (sub_eq_zero.mp (m.injective k))
  have j := (p.boundary h).outside (mem_image_of_mem _ u) (mem_image_of_mem _ v) a b
  rw [m.apply,m.apply] at j
  have y := congrArg (fun z : V => z.2.1) j
  exact Prod.ext (congrArg Prod.snd e) (Prod.ext y (congrArg Prod.fst e))

/-- Read heights directly on the original strands, without choosing axes,
computing a path in the move graph, or supplying a knot equivalence. -/
theorem unlabelled :
    let w := p.word
    IsPetalWord w ∧ w.length=2*n+1 ∧
    (∀ i<2*n+1, w[i]! = rank (2*n+1) p.height i) ∧
    (∀ i<2*n+1, ∀ j<2*n+1, w[i]! ≤ w[j]! ↔ p.height i ≤ p.height j) ∧
    {x∈K | view x=p.center}=range (fun i : Fin (2*n+1) => over p.center (p.height i)) ∧
    Function.Injective (fun i : Fin (2*n+1) => over p.center (p.height i)) ∧
    (∀ a∈K, ∀ b∈K, view a=view b → view a≠p.center → a=b) ∧
    Poly K ∧ Knot K ∧ Iso K (Petal.curve w) ∧ Spherical K (Petal.curve w) := by
  obtain ⟨m,h⟩ := p.exists_chart
  refine ⟨p.valid,p.length,?_,fun _ a _ => (p.boundary h).faithful a,p.center_set,?_,
    fun _ a _ b => p.unique a b,p.poly,p.normalize.symm.knot (realization p.valid).1,
    p.normalize,p.spherical⟩
  · intro i a
    rw [getElem!_pos p.word _ (by rw [p.length];exact a)]
    simp [word,scan]
  intro i j e
  exact Fin.ext (p.distinct.uniq i.isLt j.isLt (congrArg (fun z : V => z.2.1) e))

end Raw

end
end HardPetal.Petal.Fill.Star
