import CutAcross

namespace HardPetal.Petal.Fill.Cut
open AmbientTriangle Vertical Warp Set Board Roof
noncomputable section
variable {n i j k : ℕ} {d : Labels} {A B C X : V} {K U D : Set V}
  {x z r t s u δ : ℝ}

namespace Boundary
variable {p : Boundary n K}

theorem Clear.arm_split (h : Clear p δ) (a : i<2*n+1) (v : Tip t) :
    p.g.endArms i t = p.g.arm i t 0 δ ∪ p.tail i t δ := by
  have g := h.below _ a _ v
  ext P
  rw [Germs.endArms,tail,mem_union,p.g.arm_mem (h.pos.trans g),p.g.arm_mem h.pos,p.g.arm_mem g]
  constructor
  · rintro ⟨r,⟨s,u⟩,rfl⟩
    rcases le_total r δ with f|f
    · exact .inl ⟨_,⟨s,f⟩,rfl⟩
    exact .inr ⟨_,⟨f,u⟩,rfl⟩
  rintro (⟨r,⟨s,u⟩,rfl⟩|⟨r,⟨s,u⟩,rfl⟩)
  · exact ⟨_,⟨s,u.trans g.le⟩,rfl⟩
  exact ⟨_,⟨h.pos.le.trans s,u⟩,rfl⟩

theorem Clear.cut (h : Clear p δ) :
    K=p.g.short δ ∪ ⋃ i∈slots (2*n+1), p.long i δ := by
  have e : p.g.allArms=p.g.short δ ∪
      ⋃ i∈slots (2*n+1), p.tail i 0 δ ∪ p.tail i 1 δ := by
    rw [Germs.allArms,Germs.short,←iUnion_union_distrib]
    apply iUnion_congr;intro i
    rw [←iUnion_union_distrib]
    apply iUnion_congr;intro u
    rw [h.arm_split u (.inl rfl),h.arm_split u (.inr rfl)]
    ac_rfl
  refine p.trace.trans ?_
  rw [e,union_assoc,←iUnion_union_distrib]
  congr 1
  apply iUnion_congr;intro i
  rw [←iUnion_union_distrib]
  apply iUnion_congr;intro _
  unfold long
  ac_rfl

theorem Clear.replace (h : Clear p δ) :
    Iso K (p.g.short δ ∪ ⋃ i∈slots (2*n+1), p.g.bridge i δ) := by
  have m := Roof.family (s:=slots (2*n+1)) (l:=fun i => p.g.point i 0 δ)
    (h:=fun i => p.g.point i 1 δ) (a:=fun i => p.long i δ)
    (finite_Iio _) (fun _ => h.chain) (fun _ u _ => h.disjoint u)
    (p.g.short_poly δ) (fun _ => h.contact)
  conv => lhs; rw [h.cut]
  exact m

end Boundary

end
end HardPetal.Petal.Fill.Cut
