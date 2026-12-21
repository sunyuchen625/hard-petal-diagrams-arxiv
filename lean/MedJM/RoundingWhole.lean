import RoundingGlue

namespace PetalProjection.Rounded
open ReturnGrid Set
noncomputable section


variable {k : ℤ} {b : Branch} {l : Layout} {q : Plane}

theorem square_wall (a : outside b l q) (i : Tag) (h : valid b l i) :
    rim (xy (edge b l i).a) q := by
  intro v
  exact a i h ⟨v.1.le,v.2.le⟩

/-- The planar isotopy in every square and its corrected lift
are simultaneous ambient isotopies. At time one the latter matches
the original height parametrization on the rounded knot. -/
theorem ambient (hk : 1≤k) (b : Branch) :
    let l := layout k b
    ∃ f : Pair, (∀ q, outside b l q → f.fixed q) ∧
      (∀ i, valid b l i → ∀ s∈Icc (0:ℝ) 1,
        f.up.f (stop,piece b l i s)=patch b l i 1 s) ∧
      f.up.slice stop '' chordDiagram b l=regularized b l 1 := by
  let r := layout k b
  obtain ⟨f,h,t⟩ := partial_flow hk b _ (finite b r) (subset_refl _)
  have u : ∀ q, outside b r q → f.fixed q := fun q a => h q (square_wall a)
  refine ⟨f,u,t,?_⟩
  ext x
  constructor
  · rintro ⟨y,e,rfl⟩
    rcases e with ⟨e,a⟩|⟨i,g,p⟩
    · have j : f.up.slice stop y=y := (u _ a).2 stop y rfl
      rw [j]
      exact .inl ⟨e,a⟩
    rw [←piece_eq] at p
    obtain ⟨s,z,rfl⟩ := p
    exact .inr ⟨i,g,s,z,(t i g s z).symm⟩
  rintro (⟨e,a⟩|⟨i,g,s,z,rfl⟩)
  · exact ⟨_,.inl ⟨e,a⟩,(u _ a).2 stop _ rfl⟩
  exact ⟨_,.inr ⟨i,g,by rw [←piece_eq]; exact ⟨s,z,rfl⟩⟩,t i g s z⟩

theorem double_locus (hk : 1≤k) (b : Branch) (x : Plane) :
    doublePoint (chordDiagram b (layout k b)) x ↔
    doublePoint (regularized b (layout k b) 1) x := by
  let l := layout k b
  obtain ⟨f,h,_,t⟩ := ambient hk b
  have m (y : Plane) (d : doublePoint (regularized b l 1) y) : f.base.slice stop y=y :=
    (h y (fun i v g => noBoxDouble hk b i v g (by norm_num) le_rfl d)).1 stop
  have c := f.double (chordDiagram b l) stop x
  rw [t] at c
  constructor
  · intro a
    have s := c.mpr a
    rwa [show f.base.slice stop x=x from (f.base.slice stop).injective (m _ s)] at s
  intro d
  exact c.mp (by rw [m x d];exact d)

theorem fiber (hk : 1≤k) (b : Branch) (x : Plane)
    (h : doublePoint (chordDiagram b (layout k b)) x) (y : Space) (g : proj y=x) :
    y∈chordDiagram b (layout k b) ↔ y∈regularized b (layout k b) 1 := by
  obtain ⟨f,p,_,t⟩ := ambient hk b
  have e : f.up.slice stop y=y :=
    (p x (fun i v a => noBoxDouble hk b i v a (by norm_num) le_rfl
      ((double_locus hk b x).mp h))).2 stop y g
  rw [←t]
  exact ⟨fun r => ⟨_,r,e⟩,fun ⟨z,s,d⟩ =>
    (show z=y from (f.up.slice stop).injective (d.trans e.symm)) ▸ s⟩

end
end PetalProjection.Rounded
