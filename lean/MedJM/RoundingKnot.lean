import RoundingWhole
import WarpLemma

namespace PetalProjection.Rounded
open ReturnGrid Set
noncomputable section


open AmbientTriangle HardPetal.Warp

def restrict {D A B : Set Space} (m : RelMove D A B) : Flow Space where
  f e := (m.H (e.1.val,e.2)).2
  g e := (m.H.symm (e.1.val,e.2)).2
  direct := by fun_prop
  back := by fun_prop
  left t x := by
    have e : (t.val,(m.H (t.val,x)).2)=m.H (t.val,x) :=
      Prod.ext (m.level (t.val,x)).symm rfl
    change (m.H.symm (t.val,(m.H (t.val,x)).2)).2=x
    rw [e,m.H.symm_apply_apply]
  right t x := by
    have e : (t.val,(m.H.symm (t.val,x)).2)=m.H.symm (t.val,x) :=
      Prod.ext (invLevel m.H m.level (t.val,x)).symm rfl
    change (m.H (t.val,(m.H.symm (t.val,x)).2)).2=x
    rw [e,m.H.apply_symm_apply]
  first x := congrArg Prod.snd (m.start x)

def Flow.inverse {X : Type} [TopologicalSpace X] (p : Flow X) : Flow X :=
  ⟨p.g,p.f,p.back,p.direct,p.right,p.left,fun x =>
    (congrArg (fun y => p.g (start,y)) (p.first x)).symm.trans (p.left start x)⟩

theorem through {A B C : Set Space} (f g : Flow Space)
    (h : f.slice stop '' A=B) (k : g.slice stop '' B=C) :
    (f.thenDo g).slice stop '' A=C := by
  rw [←k,←h,image_image]
  rfl

/-- The rounded diagram is an embedded circle. The isotopies in
this statement are continuous in space and time, in both directions.
The PL part, ending at the chord and the braid, is supplied separately. -/
theorem rounded_knot {k : ℕ} (h : 1≤k) (b : Branch) :
    let l := layout k b
    let R := regularized b l 1
    let T := closed (List.replicate (2*k+1) (decide (0<signFor b)))
    Knot R ∧
    (∃ f : Flow Space, f.slice stop '' diagram b l (finalStage b)=R) ∧
    (∃ g : Flow Space, g.slice stop '' R=T) := by
  let l := layout k b
  have p : (1:ℤ)≤k := by omega
  obtain ⟨_,⟨a⟩,_,_,_,_,⟨d⟩⟩ := lemma32 h b
  obtain ⟨m,_⟩ := globalPolygonalChordReplace p b
  obtain ⟨f,_,_,e⟩ := ambient p b
  refine ⟨?_,⟨_,through (restrict m) f.up m.finish e⟩,
    ⟨_,through f.up.inverse (restrict d) ?_ d.finish⟩⟩
  · rw [←e]
    exact ⟨a.trans ((f.up.slice stop).image _)⟩
  rw [←e,image_image]
  change (fun x => f.up.g (stop,f.up.f (stop,x))) '' _=_
  simp [f.up.left]

end
end PetalProjection.Rounded
