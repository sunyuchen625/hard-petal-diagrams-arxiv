import RibbonPeriod

namespace HardPetal.Tour
open PetalProjection Surface Motion Bridge Atlas Vertical Set
noncomputable section

variable {S : Type*} [TopologicalSpace S] {c : Placement S}
variable {m : ℕ} {v o : Fin m → Bool}
variable (p : Surface.Atlas (vertexTurn v o) S) (h : Heights o)

theorem sameTime (x y : Span m) : time x=time y ↔ stamp p h x=stamp p h y := by
  rcases x with ⟨⟨d,i⟩,r⟩
  rcases y with ⟨⟨e,j⟩,s⟩
  change time (unit d i r)=time (unit e j s) ↔ stamp p h (unit d i r)=stamp p h (unit e j s)
  refine ⟨fun t => ?_,unique p h⟩
  obtain ⟨d',i',r',a,u⟩ := normal p h d i r
  obtain ⟨e',j',s',b,w⟩ := normal p h e j s
  rw [unique p h u,unique p h w] at t
  rw [u,w]
  exact tick_inj p h a b t

variable {a : ℝ} (f : fits h a)

def path (x : Span m) : Shell c :=
  surface c (level _ (f x.1.1 x.1.2 x.2)) (stamp p h x).2

theorem path_cont : Continuous (path (c:=c) p h f) := by
  have q := continuous_stamp p h
  have t : Continuous (fun x : Span m => level _ (f x.1.1 x.1.2 x.2)) :=
    ((continuous_fst.comp q).div_const a).subtype_mk _
  exact ((embedded_cont c).comp (t.prodMk (continuous_snd.comp q))).subtype_mk _

theorem samePoint (ha : 0<a) (x y : Span m) :
    path (c:=c) p h f x=path p h f y ↔ stamp p h x=stamp p h y := by
  have val (u : Span m) :
      (path (c:=c) p h f u).val = ((stamp p h u).1/a,c.pos (stamp p h u).2) :=
    slab _ ((f _ _ _).trans (by norm_num)) _
  rw [←Subtype.val_inj,val,val,Prod.mk.injEq]
  exact ⟨fun ⟨i,j⟩ => Prod.ext ((div_left_inj₀ ha.ne').mp i) (c.one j),
    fun u => by rw [u]; simp⟩

theorem covers : range (path (c:=c) p h f) = locus c p h a := by
  ext w
  constructor
  · rintro ⟨⟨⟨d,i⟩,r⟩,rfl⟩
    exact reaches p h f d i r
  · rintro ⟨d,i,r,z,w,rfl⟩
    have k : z=level _ (f d i r) := Subtype.ext w
    exact ⟨unit d i r,by rw [k]; rfl⟩

include f in
/-- Each lifted set really is one embedded circle, traversed once
in the two-pass order. The only remaining identifications in the
lift are the periodic endpoint and the ordinary subdivision joins. -/
theorem circle (hm : 0<m) (ha : 0<a) :
    Nonempty (AddCircle (1:ℝ) ≃ₜ ↥(locus c p h a)) := by
  let _ : Fact (0<period m) := ⟨period_pos hm⟩
  let loc (x : Span m) : ↥(locus c p h a) :=
    ⟨path p h f x,by rw [←covers p h f]; exact mem_range_self _⟩
  have onto : Function.Surjective loc := by
    rintro ⟨x,m⟩
    rw [←covers p h f] at m
    obtain ⟨u,e⟩ := m
    exact ⟨u,Subtype.ext e⟩
  have fibres (x y : Span m) : time x=time y ↔ loc x=loc y := by
    rw [sameTime p h,←samePoint (c:=c) p h f ha]
    exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  obtain ⟨e,_⟩ := Sphere.glue clockCont (clock_onto hm)
    ((path_cont p h f).subtype_mk _) onto fibres
  exact ⟨(AddCircle.homeomorphAddCircle 1 (period m) one_ne_zero (period_pos hm).ne').trans e⟩

end
end HardPetal.Tour
#print axioms HardPetal.Tour.circle
