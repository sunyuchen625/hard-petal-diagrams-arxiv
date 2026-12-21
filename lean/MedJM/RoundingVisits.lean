import RoundingGrid

namespace PetalProjection.Rounded
open ReturnGrid Set
noncomputable section


open HardPetal

def readings (b : Branch) (k r : ℤ) :=
  let p := labelPair b k r
  let f := firstOver p.1 p.2 b (layout k b)
  (f,!f)

def tangents (b : Branch) (k r : ℤ) :=
  let p := labelPair b k r
  let v := edge b (layout k b) p.1
  let u := edge b (layout k b) p.2
  if v.a.z>u.a.z then (direction v,direction u) else (direction u,direction v)

theorem ordered {k r : ℤ} (h : 1≤k) (a : 0≤r) (z : r≤2*k) (b : Branch) :
    tangents b k r=
    if r=2*k then (if b=.plus then (.S,.E) else (.E,.S))
    else if b=.plus then (if r=2*k-1 then (.E,.N) else (.N,.W))
    else (.N,.E) := by
  cases b <;> by_cases e : r=2*k <;> by_cases g : r=2*k-1 <;> by_cases o : r%2=0
  all_goals try omega
  all_goals
    simp [tangents,labelPair,layout,edge,Layout.top,Layout.u,Layout.X,Layout.Y, *]
    constructor <;> simp [direction,col]
    all_goals repeat' first | (solve | omega) | (solve | rfl) | split

theorem first_visits (b : Branch) :
    (List.range 3).map (fun i => (readings b 1 i).1)=
      (if b=.plus then [true,false,true] else [false,true,false]) := by
  cases b <;> decide +kernel

private def indices := List.finRange 5

theorem nine :
    word9=linearWord 4 ∧ columns9=(List.range 9).map (fun i => col 4 i) ∧
    places=indices.map (fun i => (paper .plus 2 (by decide) i).val) ∧
    roles=indices.map (fun i => readings .plus 2 i.val) := by
  refine ⟨by decide +kernel,by decide +kernel,?_,by decide +kernel⟩
  have e : indices=([0,1,2,3,4] : List (Fin 5)) := by decide +kernel
  rw [e]
  simp only [List.map_cons,List.map_nil,point]
  norm_num [places,rowCoords,planar,labelPoint,labelPair,edge,crossesAt,layout,
    Layout.u,Layout.X,col]

theorem complete9 {x : Plane} :
    x∈places ↔ doublePoint (manuscriptChart.map '' chordDiagram .plus (layout 2 .plus)) x := by
  rw [nine.2.2.1]
  constructor
  · rintro g
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp g
    exact (paper .plus 2 (by decide) i).property
  intro h
  let y : crossings .plus 2 := ⟨x,h⟩
  let f := paper .plus 2 (by decide)
  exact List.mem_map.mpr ⟨f.symm y,by simp [indices],congrArg Subtype.val (f.apply_symm_apply y)⟩

end
end PetalProjection.Rounded
