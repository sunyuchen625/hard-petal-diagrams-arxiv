import RibbonDiagram

namespace HardPetal.Bridge
open Motion Atlas PetalProjection ReturnGrid Vertical Surface Set
noncomputable section

variable {S : Type*} [TopologicalSpace S] {c : Placement S}
variable {k : ℕ} {b : Branch}

/-- Ambient version of the signed-visit argument of Lemma 3.2.
The charts are supplied by the planar construction. Each lift has its
own polygonal heights. Their common subdivision, the matching of
all heights and the two directions of the PL motion are conclusions. -/
theorem closedBraid [T2Space S] (hk : 1≤k) (i : Inputs c k b) (a : Flat i)
    (x : Heights (polygonOver k b)) (y : Heights (braidOver k b)) :
    ∃ R : ℝ, 0<R ∧ fits x R ∧ fits y R ∧ (locus c i.u x R).Nonempty ∧
      (locus c i.v y R).Nonempty ∧ Isotopic (locus c i.u x R) (locus c i.v y R) := by
  obtain ⟨l,o,r⟩ := together hk i a x y
  obtain ⟨R,pos,bound,H,pl,inv,time,initial,rest,all⟩ := carry hk i o
  have tr (d : Dart (2*k+1)) (j : Bool) (s : UnitSeg) :
      Trace l (sample i x y (d,j) s) := (r _).mpr ⟨_,_,rfl⟩
  have u : fits x R := fun d j s => (bound _ (tr d j s)).1
  have v : fits y R := fun d j s => (bound _ (tr d j s)).2
  let m : Dart (2*k+1) := ⟨⟨0,by omega⟩,true,true⟩
  refine ⟨R,pos,u,v,⟨_,reaches i.u x u m false start⟩,⟨_,reaches i.v y v m false start⟩,
    H,pl,inv,time,initial,rest,?_⟩
  ext p
  constructor
  · rintro ⟨_,⟨d,j,s,z,hz,rfl⟩,rfl⟩
    let w := level _ (v d j s)
    have t := all _ (tr d j s) (ray d j s) rfl rfl z w hz rfl
    exact ⟨d,j,s,w,rfl,congrArg Prod.snd t.symm⟩
  · rintro ⟨d,j,s,w,hw,rfl⟩
    let z := level _ (u d j s)
    have t := all _ (tr d j s) (ray d j s) rfl rfl z w rfl hw
    exact ⟨_,⟨d,j,s,z,rfl,rfl⟩,congrArg Prod.snd t⟩

end
end HardPetal.Bridge
#print axioms HardPetal.Bridge.closedBraid
