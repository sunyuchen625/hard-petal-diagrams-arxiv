import RibbonSlice

namespace HardPetal.Surface
open AmbientTriangle HardPetal.Atlas Vertical Set
noncomputable section

def coords (f : UnitSeg → Mark) (r : UnitSeg) : W :=
  ((f r).x,(f r).y,(f r).z,(f r).h)

theorem common {f : UnitSeg → Mark} (a : Polygonal fun r => (f r).x)
    (b : Polygonal fun r => (f r).y) (c : Polygonal fun r => (f r).z)
    (d : Polygonal fun r => (f r).h) :
    ∃ l : List Rule, ∀ r : UnitSeg, ∀ u : W, coords f r=u ↔
      ∃ p∈l, p.holds (arg r.val) u := by
  obtain ⟨A,ca,va⟩ := a
  obtain ⟨B,cb,vb⟩ := b
  obtain ⟨C,cc,vc⟩ := c
  obtain ⟨D,cd,vd⟩ := d
  refine ⟨A.flatMap fun a => B.flatMap fun b => C.flatMap fun c =>
    D.map (pack a b c), fun r w => ?_⟩
  constructor
  · rintro rfl
    obtain ⟨a,ma,ha⟩ := ca r
    obtain ⟨b,mb,hb⟩ := cb r
    obtain ⟨c,mc,hc⟩ := cc r
    obtain ⟨d,md,hd⟩ := cd r
    refine ⟨_,List.mem_flatMap.mpr ⟨a,ma,List.mem_flatMap.mpr ⟨b,mb,
      List.mem_flatMap.mpr ⟨c,mc,List.mem_map.mpr ⟨d,md,rfl⟩⟩⟩⟩,
      (packing _ _ _ _ _ _).mpr ⟨⟨ha,hb,hc,hd⟩,?_⟩⟩
    rw [va a ma r ha,vb b mb r hb,vc c mc r hc,vd d md r hd]
    rfl
  · rintro ⟨p,m,v⟩
    simp only [List.mem_flatMap,List.mem_map] at m
    obtain ⟨a,ma,b,mb,c,mc,d,md,rfl⟩ := m
    obtain ⟨⟨ha,hb,hc,hd⟩,eq⟩ := (packing _ _ _ _ _ _).mp v
    rw [va a ma r ha,vb b mb r hb,vc c mc r hc,vd d md r hd] at eq
    exact eq

theorem traceCollect {I : Type*} (l : List I) (g : I → List Strip) (p : Mark) :
    Trace (l.flatMap g) p ↔ ∃ i∈l, Trace (g i) p := by
  simp only [Trace,List.mem_flatMap]
  exact ⟨by rintro ⟨e,⟨i,m,h⟩,v⟩; exact ⟨i,m,e,h,v⟩,
    by rintro ⟨i,m,e,h,v⟩; exact ⟨e,⟨i,m,h⟩,v⟩⟩

theorem pieces {f : UnitSeg → Mark} (a : Polygonal fun r => (f r).x)
    (b : Polygonal fun r => (f r).y) (c : Polygonal fun r => (f r).z)
    (d : Polygonal fun r => (f r).h) :
    ∃ l : List Strip, ∀ p, Trace l p ↔ ∃ r, f r=p := by
  obtain ⟨l,h⟩ := common a b c d
  choose g hg using asStrip
  refine ⟨l.flatMap g,fun p => ?_⟩
  rw [traceCollect]
  simp only [hg]
  constructor
  · rintro ⟨w,m,r,⟨v,b⟩,rfl⟩
    have eq := (h ⟨r,v⟩ _).mpr ⟨_,m,b,rfl⟩
    exact ⟨_,congrArg mark eq⟩
  · rintro ⟨r,rfl⟩
    obtain ⟨w,m,b,e⟩ := (h r _).mp rfl
    exact ⟨w,m,r.val,⟨r.property,b⟩,congrArg mark e⟩

theorem strands {I : Type*} [Finite I] {f : I → UnitSeg → Mark}
    (a : ∀ i, Polygonal fun r => (f i r).x)
    (b : ∀ i, Polygonal fun r => (f i r).y)
    (c : ∀ i, Polygonal fun r => (f i r).z)
    (d : ∀ i, Polygonal fun r => (f i r).h) :
    ∃ l : List Strip, ∀ p, Trace l p ↔ ∃ i r, f i r=p := by
  classical
  let _ := Fintype.ofFinite I
  choose g h using fun i => pieces (a i) (b i) (c i) (d i)
  exact ⟨Finset.univ.toList.flatMap g,fun p => by simp [traceCollect,h]⟩

end
end HardPetal.Surface
#print axioms HardPetal.Surface.strands
