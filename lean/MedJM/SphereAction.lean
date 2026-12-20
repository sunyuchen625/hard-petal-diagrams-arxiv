import SphereShell

namespace HardPetal.Motion
open AmbientTriangle Atlas Set
noncomputable section

variable {S : Type*} [TopologicalSpace S] (c : Placement S)
variable {h : S ≃ₜ S} (a : Track h)

def running : Param × S ≃ₜ Param × S where
  toFun v := (v.1,a.act v.1.1.val v.1.2.val v.2)
  invFun v := (v.1,(a.act v.1.1.val v.1.2.val).symm v.2)
  left_inv _ := Prod.ext rfl (Equiv.symm_apply_apply _ _)
  right_inv _ := Prod.ext rfl (Equiv.apply_symm_apply _ _)
  continuous_toFun := continuous_fst.prodMk a.cont
  continuous_invFun := continuous_fst.prodMk a.back

theorem invariant (x y : Param × S) :
    chart c x=chart c y ↔ (chart c ∘ running a) x=(chart c ∘ running a) y := by
  rcases x with ⟨x,u⟩
  rcases y with ⟨y,v⟩
  rw [Function.comp_apply,Function.comp_apply,chart_eq,chart_eq]
  change x=y ∧ (|x.2.val|=3 ∨ u=v) ↔
    x=y ∧ (|x.2.val|=3 ∨ a.act x.1.val x.2.val u=a.act y.1.val y.2.val v)
  by_cases e : x=y
  · subst y; simp
  · simp [e]

/-- The chart-prescribed map is a homeomorphism of space-time,
including both poles. It preserves time, and inverts fibrewise. -/
structure Action where
  move : Universe c ≃ₜ Universe c
  formula : ∀ t z x, move (t,surface c z x) = (t,surface c z (a.act t.val z.val x))

theorem total [CompactSpace S] : Nonempty (Action c a) := by
  obtain ⟨e,m⟩ := Sphere.glue (chart_cont c) (chart_onto c)
    ((chart_cont c).comp (running a).continuous)
    ((chart_onto c).comp (running a).surjective) (invariant c a)
  exact ⟨e,fun t z x => m ((t,z),x)⟩

variable {c a} (A : Action c a)

theorem Action.backward (t : Time) (z : Level) (x : S) :
    A.move.symm (t,surface c z x) = (t,surface c z ((a.act t.val z.val).symm x)) := by
  apply A.move.symm_apply_eq.mpr
  rw [A.formula,Equiv.apply_symm_apply]

theorem Action.time (x : Universe c) : (A.move x).1=x.1 := by
  obtain ⟨⟨⟨t,z⟩,u⟩,rfl⟩ := chart_onto c x
  have e := congrArg Prod.fst (A.formula t z u)
  exact e

theorem Action.fixed (t : Time) (z : Level) (hz : 2 ≤ |z.val|) (x : S) :
    A.move (t,surface c z x)=(t,surface c z x) := by rw [A.formula,a.outside _ _ hz]

def zeroT : Time := ⟨0,le_rfl,zero_le_one⟩
def oneT : Time := ⟨1,zero_le_one,le_rfl⟩

theorem Action.start (x : Shell c) : A.move (zeroT,x)=(zeroT,x) := by
  obtain ⟨_,⟨⟨z,x⟩,rfl⟩⟩ := x
  change A.move (zeroT,surface c z x)=_
  rw [A.formula,show zeroT.val=0 from rfl,a.start]
  rfl

theorem Action.finish (z : Level) (hz : |z.val| ≤ 1) (x : S) :
    A.move (oneT,surface c z x)=(oneT,surface c z (h x)) := by
  rw [A.formula,show oneT.val=1 from rfl,a.finish _ hz]

def Action.compose {g : S ≃ₜ S} {b : Track g} (B : Action c b) :
    Action c (a.thenDo b) where
  move := A.move.trans B.move
  formula t z x := by rw [Homeomorph.trans_apply,A.formula,B.formula]; rfl

theorem Action.unique (B : Action c a) : A.move=B.move := by
  ext1 x
  obtain ⟨⟨⟨t,z⟩,u⟩,rfl⟩ := chart_onto c x
  exact (A.formula t z u).trans (B.formula _ _ _).symm

end
end HardPetal.Motion
#print axioms HardPetal.Motion.total
#print axioms HardPetal.Motion.Action.finish
