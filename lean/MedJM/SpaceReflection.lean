import SpaceRepresented

namespace HardPetal.Space
open AmbientTriangle Flat Set Metric Filter Topology Warp CompactSphere
noncomputable section
variable {G : Type} [Group G] {A B S T : Set V} {p q : V} {r R L : ℝ}

open MedJM Petal
variable {w u v x y : Word} {N n e b : ℕ}

def flip (a : V) : V := (-a.1,a.2)
theorem invert (x : V) : flip (flip x)=x := by simp [flip]
def reverse (p : W) := (p.1,flip p.2)

theorem through_flip (x : S3 R) : reverse x.val∈sphere (0:W) R := by
  rw [sphere_iff]
  simpa [reverse,flip,Cutoff.size] using sphere_iff.mp x.property

def mirror (x : S3 R) : S3 R := ⟨reverse x.val,through_flip x⟩
theorem mirror_twice (x : S3 R) : mirror (mirror x)=x := by
  apply Subtype.ext;simp [mirror,reverse,invert]
theorem mirror_cont (R : ℝ) : Continuous (@mirror R) := by unfold mirror reverse flip;fun_prop

def mirrorMap (R : ℝ) : S3 R ≃ₜ S3 R :=
  ⟨⟨mirror,mirror,mirror_twice,mirror_twice⟩,mirror_cont R,mirror_cont R⟩
def reflect (R : ℝ) : Track R ≃ₜ Track R := (Homeomorph.refl ℝ).prodCongr (mirrorMap R)
theorem mirror_level (R : ℝ) : Level (reflect R) := by
  have g : PLMap reverse := ⟨.time,AmbientTriangle.PL.x.neg,.y,.z⟩
  have k : PL (reflect R) := ⟨_,static g.polyhedral,fun _ _ _ => Iff.rfl⟩
  exact ⟨k,k,fun _ => rfl⟩

theorem mirror_image (R : ℝ) (A : Set V) : mirror '' cap R A=cap R (flip '' A) := by
  ext p
  constructor
  · rintro ⟨x,⟨e,t⟩,rfl⟩
    exact ⟨e,_,t,rfl⟩
  rintro ⟨e,v,t,s⟩
  exact ⟨mirror p,⟨e,show flip p.val.2∈A by rw [←s,invert];exact t⟩,mirror_twice p⟩

theorem flip_size (m : Within R A) : Within R (flip '' A) := by
  rintro _ ⟨x,v,rfl⟩
  simpa [flip,Cutoff.size] using m x v

theorem Spherical.flip (x : Spherical A B) : Spherical (Space.flip '' A) (Space.flip '' B) := by
  obtain ⟨R,h,a,b,u,t,c,v⟩ := x
  have f := mirror_level R
  refine ⟨R,h,flip_size a,flip_size b,_,(f.trans t).trans f,?_,?_⟩
  · intro x
    have r : (reflect R) (0,x)=(0,mirror x) := rfl
    rw [Homeomorph.trans_apply,Homeomorph.trans_apply,r,c]
    exact Prod.ext rfl (mirror_twice x)
  rw [show (fun x => ((((reflect R).trans u).trans (reflect R)) (1,x)).2)=
    mirror ∘ (fun x => (u (1,x)).2) ∘ mirror from rfl,Set.image_comp,Set.image_comp,mirror_image,
    show Space.flip '' (Space.flip '' A)=A by
      rw [image_image,show (fun p => Space.flip (Space.flip p))=id from funext invert,image_id],
    v,mirror_image]

theorem mirrored (v : IsPetalWord u) :
    Spherical (curve (compWord u)) (flip '' curve u) := by
  have a := Petal.mirror v
  have k := a.trans (Board.translateX 0 (-2) (Board.linear_poly x_line (poly_curve u)))
  have g : (fun x => Board.shift 0 (-2) (reflectX x))=flip := by
    funext x;simp [Board.shift,reflectX,flip];ring
  rw [image_image,g] at k
  exact realized (compact _) k

theorem related.mirror (t : related u v) (a : IsPetalWord u) (b : IsPetalWord v) :
    related (compWord u) (compWord v) := by
  have j (w : Word) : IsCompact (Space.flip '' curve w) :=
    (compact w).image (by unfold Space.flip;fun_prop)
  exact ((mirrored a).trans (Spherical.flip t) (compact _) (j u) (j v)).trans
    (mirrored b).symm (compact _) (j v) (compact _)

theorem unmirror (p : IsPetalWord u) (q : IsPetalWord v)
    (a : related (compWord u) v) : related u (compWord v) := by
  have e := a.mirror p.compWord q
  rwa [compWord_compWord p] at e

theorem Least.mirror (p : Least u) : Least (compWord u) := by
  refine ⟨p.1.compWord,fun v q t => ?_⟩
  simpa using p.2 _ q.compWord (unmirror p.1 q t)

theorem Peak.mirror (p : Peak u n e) : Peak (compWord u) n e := by
  obtain ⟨a,b,⟨v,m,g,l⟩,d⟩ := p
  refine ⟨a.compWord,fun _ q t => ?_,⟨_,m.mirror,g.mirror a m.1,by simpa using l⟩,?_⟩
  · simpa using b _ q.compWord (unmirror a q t)
  intro B
  rw [compWord_length,←d]
  constructor
  · rintro ⟨s,r,t⟩
    have k := compWord_reachableBounded_mp a.compWord t
    rw [compWord_compWord a] at k
    exact ⟨_,r.mirror,k⟩
  rintro ⟨s,r,t⟩
  exact ⟨_,r.mirror,compWord_reachableBounded_mp a t⟩

theorem mirror_excess (p : IsPetalWord u) : Peak u n e ↔ Peak (compWord u) n e := by
  refine ⟨Peak.mirror,fun h => ?_⟩
  have t := h.mirror
  rwa [compWord_compWord p] at t

end
end HardPetal.Space
