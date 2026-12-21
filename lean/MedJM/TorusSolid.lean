import TorusAnnulus

namespace HardPetal.Torus
open AmbientTriangle Warp Set
noncomputable section

/-- The product of a rectangular disk and the longitude embeds
as a solid torus about the planar rectangular core. -/
abbrev Disk := ↥{v : Pair | rectangle v}

theorem circle_compact (p : ℝ) [Fact (0<p)] : CompactSpace (AddCircle p) := by
  have e : (fun x : ℝ => (x : AddCircle p)) '' Icc 0 p=univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨t,a,b,rfl⟩ := Cycle.special x
    exact ⟨t,⟨a,b.le⟩,rfl⟩
  exact isCompact_univ_iff.mp (e ▸ isCompact_Icc.image (AddCircle.continuous_mk' p))


instance : CompactSpace Disk := by
  apply isCompact_iff_compactSpace.mp
  have e : {v : Pair | rectangle v}=Icc (0:ℝ) 2 ×ˢ Icc (0:ℝ) 1 := by
    ext v
    simp only [mem_ofPred_eq,mem_prod,mem_Icc,rectangle,and_assoc]
  rw [e];exact isCompact_Icc.prod isCompact_Icc

variable {q : ℕ}

def place (q : ℕ) (p : Pair) (v : Pair) : V := (v.1,layer q v.2 p)

def solid (q : ℕ) (z : Lon q × Disk) := place q ((longitude q).draw z.1) z.2.val
def surface (q : ℕ) (z : Lon q × Mer) := place q ((longitude q).draw z.1) (around z.2)

theorem solid_inj (q : ℕ) : Function.Injective (solid q) := by
  rintro ⟨s,⟨⟨x,d⟩,_,_,a,b⟩⟩ ⟨t,⟨⟨y,f⟩,_,_,c,g⟩⟩ e
  change (x,layer q d ((longitude q).draw s))=(y,layer q f ((longitude q).draw t)) at e
  obtain ⟨rfl,k⟩ := Prod.mk.inj e
  dsimp only at a b c g
  have w : d=f := by
    rw [←layer_dist (on_fence s) a b,k,layer_dist (on_fence t) c g]
  subst f
  have p := (longitude q).inj (layer_inj q d k)
  subst t; rfl

theorem solid_embed (q : ℕ) : Topology.IsClosedEmbedding (solid q) := by
  let _ : CompactSpace (Lon q) := circle_compact _
  apply Continuous.isClosedEmbedding _ (solid_inj q)
  have h := (longitude q).continuous
  unfold solid place layer expand
  fun_prop

def sectionAt (z : Mer) : Disk := ⟨around z,(in_rim z).1⟩

theorem surface_embed (q : ℕ) : Topology.IsClosedEmbedding (surface q) := by
  let _ : CompactSpace (Lon q) := circle_compact _
  let _ : CompactSpace Mer := circle_compact _
  have t : Topology.IsClosedEmbedding (fun v : Lon q × Mer => (v.1,sectionAt v.2)) := by
    apply Continuous.isClosedEmbedding
    · have c := meridian.continuous
      unfold sectionAt around;fun_prop
    · rintro ⟨a,x⟩ ⟨b,y⟩ e
      obtain ⟨rfl,h⟩ := Prod.mk.inj e
      exact Prod.ext rfl (meridian.inj (congrArg Subtype.val h))
  have a := (solid_embed q).comp t
  exact a

theorem on_boundary (q : ℕ) :
    range (surface q)=solid q '' {z | boundary z.2.val} := by
  ext p
  constructor
  · rintro ⟨⟨t,r⟩,rfl⟩
    exact ⟨(t,sectionAt r),in_rim r,rfl⟩
  · rintro ⟨⟨t,r⟩,h,rfl⟩
    obtain ⟨z,k⟩ := range_rim r.val h
    refine ⟨(t,z),?_⟩
    change place q _ (around z)=_
    rw [k];rfl

theorem plane (t : Lon q) :
    (solid q (t,⟨(1,1/2),by norm_num [rectangle]⟩)).1=1 := rfl

theorem in_place {p : Pair} (v : Pair) (x : Lon q) (t : Mer)
    (a : (longitude q).draw x=p) (b : around t=v) :
    surface q (x,t)=place q p v := by simp only [surface,a,b]

end
end HardPetal.Torus
