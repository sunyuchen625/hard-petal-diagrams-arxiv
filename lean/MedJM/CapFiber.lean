import CapSingle

namespace HardPetal.Petal.Fill
open AmbientTriangle Vertical Warp Set Board
noncomputable section
variable {n i j k : ℕ} {t r : ℝ} {y : Labels} {A B C : V} {F U D E : Set V}

variable {K : Set V} {a : V}

def Picture.pass (p : Picture n K) (i : ℕ) := p.frame.apply (apex n (p.paint.h i))

theorem Picture.through (p : Picture n K) (l : i<2*n+1) :
    p.pass i∈K ∧ view (p.pass i)=p.center := by
  refine ⟨?_,by simp [pass,view,apex,Frame.apply,center]⟩
  have f : apex n (p.paint.h i)∈spokeSet n p.d p.paint :=
    mem_iUnion₂.mpr ⟨i,l,.inl (left_mem_segment ..)⟩
  apply (Set.ext_iff.mp p.trace (p.pass i)).mpr
  exact .inl (mem_image_of_mem _ f)

theorem Picture.fiber (p : Picture n K) (h : 1≤n) (s : Row (2*n+1) p.paint.h) :
    {a∈K | view a=p.center}=range (fun i : Fin (2*n+1) => p.pass i) := by
  ext u
  constructor
  · rintro ⟨a,e⟩
    have v := p.trace ▸ a
    rcases v with ⟨x,g,rfl⟩|v
    · have z : proj n x=0 := by
        have f : view (p.frame.apply x)=view (p.pass 0) :=
          e.trans (p.through (by omega)).2.symm
        have c := Frame.view_eq f
        simpa [view,proj,apex] using view_proj n c
      obtain ⟨i,l,y⟩ := mem_iUnion₂.mp g
      obtain ⟨r,v₀,t,k,m,d,w,_⟩ := spoke_ray h l p.pencil y
      have z₀ : x.2.2=0 := congrArg Prod.fst z
      have z₁ : x.1=(n:ℝ) := sub_eq_zero.mp (congrArg Prod.snd z)
      have z₂ : relation n p.d (slope n) x.1 x.2.2 0 := by
        have t := on_line p.pencil (Fill.pencil n) h (by omega : 0≤2*n+1) x.1
        simpa [z₀,z₁] using t
      have z₃ : ray n i r t=0 := Prod.ext
        (le_antisymm ((relation_le p.pencil (Fill.pencil n) m z₂).mp le_rfl)
          ((relation_le p.pencil (Fill.pencil n) z₂ m).mp le_rfl)) (d.symm.trans (congrArg Prod.snd z))
      have r0 : r=0 := le_antisymm
        (le_of_not_gt (fun e => ray_ne h l e t z₃)) v₀.1
      subst r
      rcases k with rfl|rfl
      · exact ⟨⟨i,l⟩,congrArg p.frame.apply (Prod.ext z₁.symm
          (Prod.ext (by simpa [apex,color,blend] using w.symm) z₀.symm))⟩
      exact ⟨⟨_,Nat.mod_lt (i+1) (by omega : 0<2*n+1)⟩,
        congrArg p.frame.apply (Prod.ext z₁.symm (Prod.ext
          (by simpa [apex,color,blend,indices l s] using w.symm) z₀.symm))⟩
    obtain ⟨i,g,t⟩ := mem_iUnion₂.mp v
    exact ⟨⟨0,by omega⟩,(p.outer g t (p.through (i:=0) (by omega)).1
      (e.trans (p.through (by omega)).2.symm)).symm⟩
  rintro ⟨i,rfl⟩
  exact p.through i.isLt

end
end HardPetal.Petal.Fill
