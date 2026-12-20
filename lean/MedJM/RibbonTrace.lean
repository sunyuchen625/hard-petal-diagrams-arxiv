import RibbonTour

namespace HardPetal.Tour
open PetalProjection PetalProjection.Ribbon Surface Set AmbientTriangle
noncomputable section

theorem continuous_poly {f : UnitSeg → ℝ} (a : Polygonal f) : Continuous f := by
  have ar : Continuous (fun r : UnitSeg => arg r.val) :=
    continuous_const.prodMk (continuous_subtype_val.prodMk
      (continuous_const.prodMk continuous_const))
  obtain ⟨l,c,v⟩ := a
  apply continuous_iff_isClosed.mpr
  intro s m
  let d (p : Piece) := {r : UnitSeg | p.contains (arg r.val)} ∩
    {r : UnitSeg | p.affine.val (arg r.val) ∈ s}
  have e : f ⁻¹' s=⋃ p∈{q | q∈l}, d p := by
    ext r
    simp only [mem_preimage,mem_iUnion,mem_ofPred_eq,d,mem_inter_iff]
    constructor
    · intro k
      obtain ⟨p,h,z⟩ := c r
      exact ⟨p,h,z,by rwa [v p h r z]⟩
    · rintro ⟨p,h,z,k⟩
      rwa [←v p h r z]
  rw [e]
  exact l.finite_toSet.isClosed_biUnion fun p _ =>
    (p.closed.preimage ar).inter (m.preimage (p.affine.cont.comp ar))

variable {S : Type*} [TopologicalSpace S] {m : ℕ} {v o : Fin m → Bool}
variable (p : Surface.Atlas (vertexTurn v o) S) (h : Heights o)

def stamp (s : Span m) :=
  (h.onRay s.1.1 s.1.2 s.2,p.draw (Surface.ray s.1.1 s.1.2 s.2))

theorem continuous_stamp : Continuous (stamp p h) := by
  apply continuous_sigma_iff.mpr
  rintro ⟨d,i⟩
  apply (continuous_poly (h.poly d i)).prodMk
  let k : Kind := if i then .innerL else .diskL
  have g : Continuous (fun r : UnitSeg => side r .a) :=
    (continuous_subtype_val.prodMk continuous_const).subtype_mk _
  exact (p.patch (d,k)).comp g

theorem stampedPort (d : Dart m) :
    stamp p h (unit d false stop)=stamp p h (unit d true start) :=
  Prod.ext (h.junction d) (portJoin p d)

theorem stampedMid (d : Dart m) :
    stamp p h (unit d true stop)=stamp p h (unit (edgeMate d) true stop) := by
  refine Prod.ext ?_ (midJoin p d)
  change h.onRay d true stop=h.onRay (edgeMate d) true stop
  rw [h.middle,h.middle,sourceMate]

theorem stampedCross (d : Dart m) :
    stamp p h (unit d false start)=
      stamp p h (unit ⟨d.label,d.firstPass,!d.outgoing⟩ false start) := by
  refine Prod.ext ?_ (crossJoin p d)
  simp only [stamp,unit,h.crossing]

theorem distinct (i : Fin m) {a b : Bool} (e : h.atCross i a=h.atCross i b) : a=b := by
  have z := h.over i
  cases a <;> cases b <;> cases f : o i <;> simp [f] at * <;> grind

theorem unique {d e : Dart m} {i j : Bool} {r s : UnitSeg}
    (a : stamp p h (unit d i r)=stamp p h (unit e j s)) :
    time (unit d i r)=time (unit e j s) := by
  have b : h.onRay d i r=h.onRay e j s := congrArg Prod.fst a
  have z : p.draw (Surface.ray d i r)=p.draw (Surface.ray e j s) := congrArg Prod.snd a
  cases classify p z with
  | same => rfl
  | port => exact atPort _
  | back => exact (atPort _).symm
  | crossing l =>
    rw [h.crossing,h.crossing,l] at b
    have t := distinct h _ b
    rw [atCross,atCross]
    simp [visit,t,l]
  | middle u => rw [atMid,atMid,u]

end
end HardPetal.Tour
