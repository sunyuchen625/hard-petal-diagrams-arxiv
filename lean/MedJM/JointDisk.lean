import JointRules

namespace HardPetal.Joint
open AmbientTriangle AmbientTriangle.Disk Motion Atlas Fill
noncomputable section

def ins (t z : ℝ) (u : W) : W := (t,u.2.1,u.2.2.1,z)
def takeXY (_ _ : ℝ) (u : W) : W := atXY (xy u)
def run (f : Point → Point) (t z : ℝ) (u : W) := takeXY t z (extend rho f (ins t z u))

theorem joint {f g : Point → Point} (m : Half f g) :
    Pieces (fun t z u v => run f t z u = v) := by
  have i : Map ins := ⟨.t,.x,.y,.z⟩
  have b : Map takeXY := ⟨.c 0,.x,.y,.c 0⟩
  apply (((affine i).comp (lift (graph (extend_poly m rhoPL rho0)))).comp (affine b)).change
  intro t z u v
  constructor
  · rintro ⟨_,⟨_,rfl,rfl⟩,rfl⟩; rfl
  · rintro rfl; exact ⟨_,⟨_,rfl,rfl⟩,rfl⟩

theorem inCoords {v : Q → W} {f : Vector}
    (c : Bi sq v) (m : Pieces (fun t z u w => f t z u=w))
    (a : ℝ → ℝ → Q → Q) (k : ∀ t z p, f t z (sq p)=sq (a t z p)) :
    Pieces (fun t z x y => ∃ p, v p=x ∧ v (a t z p)=y) := by
  apply (((lift c.bwd).comp m).comp (lift c.fwd)).change
  intro t z x y
  constructor
  · rintro ⟨_,⟨_,⟨p,rfl,rfl⟩,rfl⟩,q,e,rfl⟩
    obtain rfl := inj (e.trans (k t z p))
    exact ⟨p,rfl,rfl⟩
  · rintro ⟨p,rfl,rfl⟩
    exact ⟨_,⟨_,⟨p,rfl,rfl⟩,k _ _ p⟩,a t z p,rfl,rfl⟩

variable {S : Type*} [TopologicalSpace S] {c : Placement S}
variable {u : Patch c} {h : S ≃ₜ S}

def linearTrack (c : Placement S) (f : ℝ → ℝ → S → S) :=
  Pieces (fun t z x y => ∃ v, tag c v=x ∧ tag c (f t z v)=y)

theorem patch (f : Fixed u h) (r : Regular c h) (b : Fits c sq u.rest) :
    linearTrack c (step f r) := by
  have a := inCoords u.chart (joint (half f r)) (diskAt (half f r)) (fun _ _ _ => rfl)
  have d := inCoords b (affine identity) (fun _ _ x => x) (fun _ _ _ => rfl)
  apply (a.or d).change
  intro t z x y
  constructor
  · rintro (⟨p,rfl,rfl⟩|⟨p,rfl,rfl⟩)
    · exact ⟨u.loc p,rfl,congrArg (tag c) (inDisk f r _ _ p)⟩
    · exact ⟨u.rest p,rfl,congrArg (tag c) (inRest f r _ _ p)⟩
  · rintro ⟨p,rfl,rfl⟩
    rcases u.covers p with ⟨v,rfl⟩|⟨v,rfl⟩
    · exact .inl ⟨v,rfl,congrArg (tag c) (inDisk f r _ _ v).symm⟩
    · exact .inr ⟨v,rfl,congrArg (tag c) (inRest f r _ _ v).symm⟩

theorem linearTrack.comp {a b : ℝ → ℝ → S → S} (ha : linearTrack c a) (hb : linearTrack c b) :
    linearTrack c (fun t z x => b t z (a t z x)) := by
  apply (Pieces.comp ha hb).change
  intro t z x y
  constructor
  · rintro ⟨_,⟨v,rfl,rfl⟩,w,m,rfl⟩
    obtain rfl := tag_inj c m
    exact ⟨v,rfl,rfl⟩
  · rintro ⟨v,rfl,rfl⟩
    exact ⟨_,⟨v,rfl,rfl⟩,a t z v,rfl,rfl⟩

end
end HardPetal.Joint
#print axioms HardPetal.Joint.patch
