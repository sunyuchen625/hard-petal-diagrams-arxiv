import RibbonWeights

namespace HardPetal.Surface
open PetalProjection PetalProjection.Ribbon
noncomputable section

variable {m : ℕ}

def start : UnitSeg := ⟨0,le_rfl,zero_le_one⟩
def stop : UnitSeg := ⟨1,zero_le_one,le_rfl⟩

/-- All possible identifications on the split core. -/
inductive Touch : Dart m → Bool → UnitSeg → Dart m → Bool → UnitSeg → Prop
  | same (d i r) : Touch d i r d i r
  | crossing {d e} : d.label=e.label → Touch d false start e false start
  | middle {d e} : sourceDart d=sourceDart e → Touch d true stop e true stop
  | port (d) : Touch d false stop d true start
  | back (d) : Touch d true start d false stop

variable {d e : Dart m} {r s : UnitSeg}

theorem head (a : ∀ w, value w d false r=value w e false r) :
    Touch d false r e false r := by
  by_cases b : r.val=0
  · have u : r=start := Subtype.ext b
    subst r
    have k : Node.crossing d.label=Node.crossing e.label :=
      equalNode fun w => by simpa [value,start] using a w
    exact .crossing (Node.crossing.inj k)
  by_cases h : d=e
  · subst e; exact .same _ _ _
  have t := a (marker (M e))
  simp [marker,M,value,h] at t
  exact (b t.symm).elim

theorem tail (a : ∀ w, value w d true r=value w e true r) :
    Touch d true r e true r := by
  by_cases b : r.val=1
  · have u : r=stop := Subtype.ext b
    subst r
    have k : mid d=mid e := equalNode fun w => by simpa [value,stop] using a w
    exact .middle (Node.middle.inj k).1
  by_cases h : d=e
  · subst e; exact .same _ _ _
  have t := a (marker (M e))
  simp [marker,M,mid,value,h] at t
  exact (b (by linarith)).elim

theorem meet (a : ∀ w, value w d false r=value w e true s) :
    r=stop ∧ s=start ∧ d=e := by
  have h := a gate
  rw [gateAt,gateAt] at h
  have f := r.property.2
  have g := s.property.1
  simp only [Bool.false_eq_true,↓reduceIte] at h
  have u : r=stop := Subtype.ext (show r.val=1 by linarith)
  have v : s=start := Subtype.ext (show s.val=0 by linarith)
  subst r s
  have k : M d=M e := equalNode fun w => by simpa [value,start,stop] using a w
  exact ⟨rfl,rfl,(Node.port.inj k).1⟩

theorem classify {S : Type*} [TopologicalSpace S] {v o : Fin m → Bool}
    (u : Atlas (vertexTurn v o) S) {i j : Bool}
    (h : u.draw (ray d i r)=u.draw (ray e j s)) :
    Touch d i r e j s := by
  have a := read u h
  have k := a gate
  rw [gateAt,gateAt] at k
  cases i <;> cases j
  · obtain rfl := (show r=s from Subtype.ext (add_left_cancel k))
    exact head a
  · obtain ⟨rfl,rfl,rfl⟩ := meet a
    exact .port _
  · obtain ⟨rfl,rfl,rfl⟩ := meet (fun w => (a w).symm)
    exact .back _
  · obtain rfl := (show r=s from Subtype.ext (add_left_cancel k))
    exact tail a

end
end HardPetal.Surface
#print axioms HardPetal.Surface.classify
