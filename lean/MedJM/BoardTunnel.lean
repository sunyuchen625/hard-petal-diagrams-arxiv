import BoardLower

namespace HardPetal.Board
open AmbientTriangle Vertical Warp Set
noncomputable section

variable {A : Set V} {u v a b x y i j z w t : ℝ}

theorem Room.far_side (p : Room A u v a b x) (e : stem v b x i j z w)
    (f : lower u v a b x i j t y) : z=t ∧ w=y := by
  have d := (bottom_stem e p.right).2.2
  rcases f with f|f|⟨m,r,_,_,g,h,k⟩
  · exact (p.ne (f.2.1.symm.trans e.2.1)).elim
  · obtain ⟨rfl,_,r,_,_,rfl,rfl⟩ := e
    obtain ⟨rfl,_,s,_,_,eq,rfl⟩ := f
    exact ⟨rfl,congrArg Neg.neg (uniq_blend p.right eq)⟩
  · have hr : r=3 := uniq_step p.ne (g.symm.trans (e.2.1.trans (step_end ..).symm))
    rw [e.1,d m,h,k,hr,show peak 3=0 by norm_num [peak],sub_zero]
    exact ⟨rfl,rfl⟩

theorem Room.unique (p : Room A u v a b x) (e : lower u v a b x i j z w)
    (f : lower u v a b x i j t y) : z=t ∧ w=y := by
  rcases e with e|e|e
  · exact p.side e f
  · exact p.far_side e f
  have d : lower u v a b x i j z w := .inr (.inr e)
  rcases f with f|f|⟨_,r,_,_,g,h,k⟩
  · exact ⟨(p.side f d).1.symm,(p.side f d).2.symm⟩
  · exact ⟨(p.far_side f d).1.symm,(p.far_side f d).2.symm⟩
  obtain ⟨_,s,_,_,m,rfl,rfl⟩ := e
  rw [uniq_step p.ne (g.symm.trans m)] at h k
  exact ⟨h.symm,k.symm⟩

theorem Room.safe (p : Room A u v a b x) :
    Safe (fun i j z w => ((i,j,z)∈A ∧ w=z) ∨ lower u v a b x i j z w) := by
  rintro i j z w t y (⟨m,rfl⟩|e) (⟨k,rfl⟩|f)
  · exact ⟨id,id⟩
  · have ⟨l,_,g⟩ := p.fixed m f
    exact ⟨fun h => (g.mp (le_antisymm l h)).ge,fun h => (not_lt.mpr l h).elim⟩
  · have ⟨_,l,g⟩ := p.fixed k e
    exact ⟨fun _ => l,fun h => l.lt_of_ne (mt g.mpr h.ne)⟩
  obtain ⟨rfl,rfl⟩ := p.unique e f
  exact ⟨fun _ => le_rfl,fun h => (lt_irrefl _ h).elim⟩

theorem Room.route (p : Room A u v a b x) :
    Iso (A∪arch u v a b x) (A∪tunnel u v a b x) := by
  have e : Iso (A∪arch u v a b x) (A∪elbow u v a b x) := by
    unfold arch elbow
    rw [←union_assoc,←union_assoc]
    apply bend _ _ _ (.join p.poly (.join (.line ..) (.line ..)))
    rintro j z (g|g|g)
    · exact (p.free _ _ g).elim
    · exact (flat_at g).2.1
    exact (flat_at g).2.1
  refine e.trans (Wires.iso (d:=.Z) (.join (p.poly.fixed ?_)
    (.join (.join (.Z ?_) (.Z ?_)) (arc3_Z ?_))) p.safe)
  · exact fun _ _ _ h => .inl ⟨h,rfl⟩
  · intro r l k
    simp only [stay]
    exact .inr (.inl ⟨rfl,rfl,r,l,k,rfl,by simp [blend]⟩)
  · intro r l k
    simp only [stay]
    exact .inr (.inr (.inl ⟨rfl,rfl,r,l,k,rfl,by simp [blend]⟩))
  · intro r l k
    exact .inr (.inr (.inr ⟨rfl,r,l,k,rfl,by simp [blend],by unfold blend;ring⟩))

end
end HardPetal.Board
