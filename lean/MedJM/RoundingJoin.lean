import RoundingFlow

namespace PetalProjection.Rounded
open ReturnGrid Set
noncomputable section


def chord (p : XY) (a d : Dir) (z Z s : ℝ) :=
  liftPoint (chordToRounding p a d 0 s) ((1-s)*z+s*Z)

def rim (p : XY) (q : Plane) := q∉innerOpen p

def Pair.fixed (f : Pair) (q : Plane) : Prop :=
  (∀ t, f.base.f (t,q)=q) ∧ ∀ t x, proj x=q → f.up.f (t,x)=x

theorem join_flow (p : XY) {a d : Dir} (h : d≠opposite a) (z Z : ℝ) :
    ∃ f : Pair, (∀ q, rim p q → f.fixed q) ∧
      ∀ s∈Icc (0:ℝ) 1, f.up.f (stop,chord p a d z Z s)=localCurve p a d z Z 1 s := by
  obtain ⟨u,v,m,n,g,k,r,w,e⟩ := chordToRoundingAmbient p h
  let b : Flow Plane := ⟨u,v,m,n,g,k,r⟩
  let c := fun q => (Z-z)*deltaZ p a d q
  let f := correctedLift b c (continuous_const.mul (deltaZ_cont p a d))
  refine ⟨f,fun q l => ⟨fun t => w t q l,?_⟩,?_⟩
  · intro t x j
    change liftPoint (u (t,proj x)) (x.2.2+t.val*((Z-z)*deltaZ p a d (proj x)))=x
    rw [j,w t q l,vanishes a d l,mul_zero,mul_zero,add_zero,←j]
    rfl
  intro s a'
  change liftPoint (u (stop,chordToRounding p a d 0 s))
    ((1-s)*z+s*Z+1*((Z-z)*deltaZ p a d (chordToRounding p a d 0 s)))=_
  rw [e stop s a',one_mul,corrected p a h z Z s a']
  change liftPoint (chordToRounding p a d 1 s) _=_
  rw [chordToRounding_at_one]
  simp [localCurve,rounding]

def piece (b : Branch) (l : Layout) (i : Tag) (s : ℝ) :=
  let e := edge b l i
  let f := edge b l (prev b l i)
  chord (xy e.a) (direction f) (direction e) f.b.z e.a.z s

theorem piece_eq (b : Branch) (l : Layout) (i : Tag) :
    piece b l i '' Icc (0:ℝ) 1=segment ℝ (joinA b l i) (joinE b l i) := by
  rw [segment_eq_image]
  congr 1
  ext s <;> simp [piece,chord,joinA,joinE,liftPoint,atZ,chordToRounding_at_zero]

theorem piece_inside (b : Branch) (l : Layout) (i : Tag) {s : ℝ} (u : s∈Icc (0:ℝ) 1) :
    proj (piece b l i s)∈inner (xy (edge b l i).a) :=
  chordToRounding_inside _ _ _ (by norm_num : (0:ℝ)∈Icc (0:ℝ) 1) u

end
end PetalProjection.Rounded
