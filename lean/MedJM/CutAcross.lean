import CutTails

namespace HardPetal.Petal.Fill.Cut
open AmbientTriangle Vertical Warp Set Board Roof
noncomputable section
variable {n i j k : ℕ} {d : Labels} {A B C X : V} {K U D : Set V}
  {x z r t s u δ : ℝ}

namespace Boundary
variable {p : Boundary n K}

theorem split_outline (a : A∈p.both i δ) :
    A∈p.curve i ∨ (∃ t, Tip t ∧ A∈p.tail i t δ) ∨ A∈p.g.bridge i δ := by
  rcases a with ((l|l)|l)|l
  · exact .inr (.inl ⟨_,.inl rfl,l⟩)
  · exact .inl l
  · exact .inr (.inl ⟨_,.inr rfl,l⟩)
  exact .inr (.inr l)

theorem Clear.fixed (h : Clear p δ) (a : i<2*n+1) (b : j<2*n+1)
    (v : A∈p.curve i) (w : B∈p.both j δ) (e : view A=view B) : i=j := by
  rcases split_outline w with u|⟨t,s,u⟩|u
  · exact by_contra fun q => Roof.away (p.apart i a j b q) v u e
  · exact (h.old_edge a b s v u e).1
  exact (Roof.away (h.misses j b) u (mem_iUnion₂.mpr ⟨i,a,v⟩) e.symm).elim

theorem Clear.locate (h : Clear p δ) (a : i<2*n+1) (f : A∈p.both i δ)
    (k : A∉p.curve i) :
    ∃ r t, Loc n i δ r t ∧ proj n A=polar n p.g.d i r t := by
  rcases split_outline f with u|⟨t,s,u⟩|u
  · contradiction
  · obtain ⟨r,m,rfl⟩ := h.tail_mem a s u
    exact ⟨r,t,⟨a,h.pos.trans_le m.1,s.unit,.inr s⟩,p.g.projection ..⟩
  obtain ⟨t,m,z,_⟩ := p.g.bridge_view u
  exact ⟨δ,t,⟨a,h.pos,m,.inl rfl⟩,z⟩

theorem Clear.disjoint (h : Clear p δ) (a : i<2*n+1) (b : j<2*n+1) (k : i≠j) :
    Disjoint (view '' p.both i δ) (view '' p.both j δ) := by
  apply disjoint_left.mpr
  rintro _ ⟨P,f,rfl⟩ ⟨Q,g,e⟩
  have m : P∉p.curve i := fun v => k (h.fixed a b v g e.symm)
  have w : Q∉p.curve j := fun v => k (h.fixed b a v f e).symm
  obtain ⟨r,t,c,l⟩ := h.locate a f m
  obtain ⟨s,u,d,o⟩ := h.locate b g w
  have v := view_proj n e.symm
  rw [l,o] at v
  exact k (c.unique p.count p.g.pencil h.pos d v).1

theorem Clear.contact (h : Clear p δ) (a : i<2*n+1) :
    Seam (p.both i δ) (p.g.short δ) {p.g.point i 0 δ,p.g.point i 1 δ} := by
  intro P f Q g e
  obtain ⟨j,b,u,w,s,d,rfl⟩ := Germs.short_mem h.pos g
  have endpoint : ∀ t, Tip t → p.g.point i t δ∈({p.g.point i 0 δ,p.g.point i 1 δ} : Set V) := by
    rintro t (rfl|rfl) <;> simp
  rcases split_outline f with v|⟨t,z,v⟩|v
  · have q := h.below _ b _ w
    have m := p.meets a b w d.1 (d.2.trans q.le) v e
    exact ((d.2.trans_lt q).ne m.2.1).elim
  · obtain ⟨r,c,rfl⟩ := h.tail_mem a z v
    obtain ⟨rfl,rfl,rfl⟩ := Germs.tips p.count a b z w e (h.pos.trans_le c.1) d.1
    obtain rfl := le_antisymm c.1 d.2
    exact ⟨rfl,endpoint _ z⟩
  obtain ⟨t,z,v,r⟩ := p.g.bridge_view v
  have y := view_proj n e
  rw [v,Germs.projection] at y
  have l : Loc n i δ δ t := ⟨a,h.pos,z,.inl rfl⟩
  have m : 0<s := d.1.lt_of_ne (by
    intro k
    rw [←k] at y
    exact l.off p.count p.g.pencil h.pos (y.trans (by simp [polar])))
  obtain ⟨rfl,rfl,rfl⟩ := l.unique p.count p.g.pencil h.pos ⟨b,m,w.unit,.inr w⟩ y
  have a' : P=p.g.point i t δ := by
    refine Prod.ext (congrArg Prod.snd e) (Prod.ext ?_ (congrArg Prod.fst e))
    rcases w with rfl|rfl <;> simpa [blend] using r
  exact ⟨a',a'.symm ▸ endpoint _ w⟩

end Boundary

end
end HardPetal.Petal.Fill.Cut
