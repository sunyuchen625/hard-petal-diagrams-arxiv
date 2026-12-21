import SpacePoles
import JointRules

namespace HardPetal.Space
open AmbientTriangle Flat Set Metric Filter Topology Warp CompactSphere
noncomputable section
variable {G : Type} [Group G] {A B S T : Set V} {p q : V} {r R L : ℝ}

open Joint

/-- Finite closed polyhedral pieces jointly in real time and four
ambient coordinates. Auxiliary level is fixed at zero. -/
def PL (e : Track R → Track L) := ∃ r : Rel, Pieces r ∧
  ∀ (t : ℝ) (x : S3 R) (y : W), r t 0 x.val y ↔ (e (t,x)).2.val=y

theorem PL.identity (R : ℝ) : PL (id : Track R → Track R) :=
  ⟨_,Joint.affine Joint.identity,fun _ _ _ => Iff.rfl⟩

theorem PL.comp {e : Track R → Track L} {f : Track L → Track r} (a : PL e) (b : PL f)
    (t : ∀ p, (e p).1=p.1) : PL (f ∘ e) := by
  obtain ⟨r,u,k⟩ := a
  obtain ⟨s,v,g⟩ := b
  refine ⟨_,u.comp v,?_⟩
  intro z x y
  change (∃ w, r z 0 x.val w ∧ s z 0 w y) ↔ _
  simp only [k,exists_eq_left']
  rw [g]
  have h : (z,(e (z,x)).2)=e (z,x) := Prod.ext (t (z,x)).symm rfl
  rw [h];rfl

def coordinates : Vector := fun t _ w => (t,w.2)
theorem affine_coordinates : Map coordinates := ⟨.t,Joint.identity.2⟩

def upper (a b c : AmbientTriangle.Piece) : Joint.Piece where
  dom t _ x := a.contains (t,x.2) ∧ b.contains (t,x.2) ∧ c.contains (t,x.2)
  formula t _ x :=
    (x.1,a.affine.val (t,x.2),b.affine.val (t,x.2),c.affine.val (t,x.2))
  region := ((Cell.poly a.halfspaces).inter
    ((Cell.poly b.halfspaces).inter (Cell.poly c.halfspaces))).pre affine_coordinates
  linear := ⟨Joint.identity.1,affine_coordinates.pull (.form a.affine),
    affine_coordinates.pull (.form b.affine),affine_coordinates.pull (.form c.affine)⟩

theorem poly {g : W → W} (h : PolyhedralMap g) :
    Pieces (fun t _ x y => (x.1,(g (t,x.2)).2)=y) := by
  obtain ⟨_,⟨l,a,u⟩,⟨m,b,v⟩,k,c,w⟩ := h
  refine ⟨l.flatMap (fun i => m.flatMap (fun j => k.map (upper i j))),?_⟩
  intro t z x y
  simp only [List.mem_flatMap,List.mem_map]
  constructor
  · intro e
    obtain ⟨i,p,r⟩ := a (t,x.2)
    obtain ⟨j,q,s⟩ := b (t,x.2)
    obtain ⟨d,n,o⟩ := c (t,x.2)
    refine ⟨_,⟨i,p,j,q,d,n,rfl⟩,⟨r,s,o⟩,?_⟩
    rw [←e];exact Prod.ext rfl (Prod.ext (u i p _ r).symm
      (Prod.ext (v j q _ s).symm (w d n _ o).symm))
  rintro ⟨_,⟨i,p,j,q,d,n,rfl⟩,⟨r,s,o⟩,e⟩
  rw [←e]
  exact Prod.ext rfl (Prod.ext (u i p _ r) (Prod.ext (v j q _ s) (w d n _ o)))

theorem unrestricted {e : Track R → Track R} (h : Facets e) : PL e := by
  obtain ⟨g,u,d⟩ := h
  have pos : Cell (fun _ _ x => 0≤x.1) := .half Joint.identity.1
  have neg : Cell (fun _ _ x => x.1≤0) := by
    simpa using (Cell.half (Aff.mul (-1) Joint.identity.1))
  refine ⟨_,((poly u).cut pos).or (restricted neg),?_⟩
  intro t x y
  have k (p : 0≤x.val.1) : (e (t,x)).2.val=(x.val.1,(g (t,x.val.2)).2) :=
    Prod.ext (d t x).2.1 ((d t x).2.2.1 p)
  constructor
  · rintro (⟨a,rfl⟩|⟨a,rfl⟩)
    · exact k a
    rw [(d t x).2.2.2 a]
  intro j
  rcases le_total 0 x.val.1 with a|a
  · exact .inl ⟨a,(k a).symm.trans j⟩
  exact .inr ⟨a,by rwa [(d t x).2.2.2 a] at j⟩

end
end HardPetal.Space
