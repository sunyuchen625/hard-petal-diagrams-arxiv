import WarpBoundary

namespace HardPetal.Warp
open AmbientTriangle Vertical Set
noncomputable section

namespace CompactSphere
open Cutoff

variable {A B : Set V} {R r : ℝ}

theorem close_up (p : 0<R) (a : Within R A) (h : RelMove (far r) A B)
    (b : r≤R) : SphereIso R A B := by
  have k : anchor R h.H := fun t v q => h.fixed t v (far_iff.mpr (b.trans q))
  let H := act k h.level
  have m : Within R B := by
    intro x e
    obtain ⟨v,s,rfl⟩ := h.finish.symm.subset e
    exact interior k _ _ (a v s)
  have action (x : S3 R) (e : x.val.1=R) :
      (H (1,x)).2.val=(R,(h.H (1,x.val.2)).2) := by
    change (run k (1,x)).2.val=_
    simp [run,e,top,p.le]
  refine ⟨a,m,H,facets k h.forward,facets (inverse k) h.backward,fun _ => rfl,
    ?_,fun t x => acts k h.level p x t,?_⟩
  · intro x
    change run k (0,x)=_
    unfold run
    split
    · simp [top,h.start]
    · rfl
  · ext y
    constructor
    · rintro ⟨x,⟨e,u⟩,rfl⟩
      have q := congrArg Prod.snd (action x e).symm
      exact ⟨congrArg Prod.fst (action x e),h.finish.subset
        ⟨x.val.2,u,q⟩⟩
    · rintro ⟨e,u⟩
      obtain ⟨v,s,t⟩ := h.finish.symm.subset u
      let x : S3 R := ⟨(R,v),cap_mem p a v s⟩
      refine ⟨x,⟨rfl,s⟩,Subtype.ext ?_⟩
      exact (action x rfl).trans (Prod.ext e.symm t)

theorem transfer (a : IsCompact A) (h : Iso A B) :
    ∃ L : ℝ, 0<L ∧ ∀ R≥L, SphereIso R A B := by
  obtain ⟨r,p,⟨t⟩⟩ := h
  obtain ⟨u,_,w⟩ := bound a
  refine ⟨max r u,p.trans_le (le_max_left ..),?_⟩
  intro R v
  obtain ⟨c,d⟩ := max_le_iff.mp v
  exact close_up (p.trans_le c) (fun x e => (w x e).trans_le d) t c

open ReturnGrid PetalProjection

/-- A common sphere contains both descriptions of the knot and
the explicit signed braid. Both ambient motions are the identity
off its top face, with finite PL formulas in both directions. -/
theorem lemma32 {k : ℕ} (hk : 1≤k) (b : Branch) :
    let l := layout k b
    let D := diagram b l (finalStage b)
    let C := chordDiagram b l
    let T := standard k b
    ∃ L : ℝ, 0<L ∧ ∀ R≥L, SphereIso R D T ∧ SphereIso R C T ∧
      Nonempty (AddCircle (1:ℝ) ≃ₜ ↥(cap R D)) ∧
      Nonempty (AddCircle (1:ℝ) ≃ₜ ↥(cap R C)) ∧
      Nonempty (AddCircle (1:ℝ) ≃ₜ ↥(cap R T)) := by
  obtain ⟨p,kn,d,c,t⟩ := original hk b
  have u {A B : Set V} (h : Iso A B) (q : IsCompact A) : IsCompact B := by
    obtain ⟨_,_,⟨f⟩⟩ := h
    rw [←f.finish]
    exact q.image (slice f.H f.level 1).continuous
  obtain ⟨a,l,v⟩ := transfer (u d p) (d.symm.trans t)
  obtain ⟨r,_,w⟩ := transfer (u c p) (c.symm.trans t)
  refine ⟨max a r,l.trans_le (le_max_left ..),?_⟩
  intro R e
  obtain ⟨s,z⟩ := max_le_iff.mp e
  have m {A : Set V} (f : Knot A) (x : Within R A) :
      Nonempty (AddCircle (1:ℝ) ≃ₜ ↥(cap R A)) :=
    f.elim fun i => (cap_shape (l.trans_le s) x).elim fun j => ⟨i.trans j⟩
  exact ⟨v R s,w R z,m (d.knot kn) (v R s).1,m (c.knot kn) (w R z).1,
    m (t.knot kn) (v R s).2.1⟩

end CompactSphere

end
end HardPetal.Warp
#print axioms HardPetal.Warp.CompactSphere.lemma32
