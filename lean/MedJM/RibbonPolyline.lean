import RibbonHeights

/-! Parametric segments over the cores of the ribbon charts.
The affine cells are closed, so a repeated endpoint never falls
through a gap between two pieces. -/
namespace HardPetal.Surface
open PetalProjection AmbientTriangle HardPetal.Atlas Vertical Set
noncomputable section
variable {S : Type*} [TopologicalSpace S] {m : ℕ} {t : Dart m → Dart m}
variable {c : Placement S} {p : Surface.Atlas t S}

theorem forwardRay (a : Triangulated c p) (d : Dart m) (i : Bool) :
    Poly (HardPetal.Atlas.join (fun r : UnitSeg => arg r.val)
      (fun r => tag c (p.draw (ray d i r)))) := by
  let tile := (d,if i then PetalProjection.Ribbon.Kind.innerL else .diskL)
  have g := (a tile).fwd
  obtain ⟨l,h⟩ := g
  let edge (r : Rule) : Rule :=
    ⟨(Disk.axis true).scale (-1) :: r.dom,r.act⟩
  refine ⟨l.map edge,fun x y => ?_⟩
  constructor
  · rintro ⟨r,rfl,rfl⟩
    let q := side r .a
    obtain ⟨u,v,hp,w⟩ := (h (tri q) (tag c (p.draw ⟨tile,q⟩))).mp ⟨q,rfl,rfl⟩
    refine ⟨_,List.mem_map.mpr ⟨u,v,rfl⟩,List.forall_mem_cons.mpr ⟨?_,hp⟩,w⟩
    simp [LinearForm.scaleVal,Disk.axis_val,Disk.xy,arg,Disk.coord]
  · rintro ⟨u,v,hp,w⟩
    obtain ⟨j,o,rfl⟩ := List.mem_map.mp v
    obtain ⟨z,b⟩ := List.forall_mem_cons.mp hp
    obtain ⟨⟨⟨s,r⟩,hs,hr,he⟩,rfl,rfl⟩ := (h _ _).mpr ⟨_,o,b,w⟩
    simp [LinearForm.scaleVal,Disk.axis_val,Disk.xy,Disk.coord,tri,Disk.atXY] at z
    dsimp at hs hr he
    have hz : r=0 := le_antisymm z hr
    subst r
    exact ⟨⟨s,hs,by linarith⟩,rfl,rfl⟩

theorem axisRay {v : UnitSeg → W} {f : Formula → LinearForm} {e : W → ℝ}
    (a : Poly (HardPetal.Atlas.join (fun r : UnitSeg => arg r.val) v))
    (m : ∀ k u, (f k).val u=e (k.val u)) : Polygonal (fun r => e (v r)) := by
  obtain ⟨l,h⟩ := a
  let extract (p : Rule) : Piece := ⟨p.dom,f p.act⟩
  refine ⟨l.map extract,?_,?_⟩
  · intro r
    obtain ⟨j,b,w⟩ := (h (arg r.val) (v r)).mp ⟨r,rfl,rfl⟩
    exact ⟨_,List.mem_map.mpr ⟨_,b,rfl⟩,w.1⟩
  · intro j b r w
    obtain ⟨d,u,rfl⟩ := List.mem_map.mp b
    obtain ⟨s,y,o⟩ := (h (arg r.val) (d.act.val (arg r.val))).mpr ⟨_,u,w,rfl⟩
    obtain rfl := (show s=r from Subtype.ext (congrArg (fun x : W => x.2.1) y))
    exact (m _ _).trans (congrArg e o.symm)

theorem projected (a : Triangulated c p) (d : Dart m) (i : Bool) :
    Polygonal (fun r => (c.pos (p.draw (ray d i r))).1) ∧
    Polygonal (fun r => (c.pos (p.draw (ray d i r))).2.1) :=
  ⟨axisRay (f:=Formula.x) (e:=fun x => x.2.1) (forwardRay a d i) (fun _ _ => rfl),
   axisRay (f:=Formula.y) (e:=fun x => x.2.2.1) (forwardRay a d i) (fun _ _ => rfl)⟩

end
end HardPetal.Surface
