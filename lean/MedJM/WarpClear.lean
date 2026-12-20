import WarpLoom

namespace HardPetal.Warp
open AmbientTriangle Vertical Set
noncomputable section

variable {N : ℕ} (g : Loom N)
namespace Loom

theorem bar_high {a b x y z t : ℝ} (h : (x,y,z)∈bar a b t 0) :
    z<1 ∨ z=1 ∧ y=t ∧ (x=a ∨ x=b) := by
  simp only [bar,mem_union,interp,stay,Prod.mk.injEq,zero_div,sub_zero,add_zero] at h
  rcases h with (⟨r,l,u,m,e,k⟩|⟨r,l,u,m,e,k⟩)|⟨r,l,u,m,e,k⟩
  all_goals simp only [blend] at *; grind

theorem clear_base {j : ℕ} (a : j≤1) : (g.down j a).clear g.base := by
  have big := g.big
  intro y z m
  change (g.c j,y,z)∈g.base at m
  change z<1 ∨ z=1 ∧ (y=tick j ∨ y=tick (N+j-2))
  rcases m with h|h
  · obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp h
    change i<N at hi
    rcases bar_high h with t|⟨t,rfl,k|k⟩
    · exact .inl t
    · have := (g.same _ _ (by omega) (by omega)).mp k
      exact .inr ⟨t,.inl (congrArg tick (by omega))⟩
    · have := (g.same _ _ (by omega) (by omega)).mp k
      exact .inr ⟨t,.inr (congrArg tick (by omega))⟩
  · obtain ⟨i,⟨l,r⟩,h⟩ := mem_iUnion₂.mp h
    have e : g.c i=g.c j := by
      obtain ⟨_,_,_,h⟩ := interp.mp h
      exact (stay ..).symm.trans (congrArg Prod.fst h)
    exact (g.diff (by omega) (by omega) (by omega) (by omega) e.symm).elim

theorem in_plane {x y z a b t u v : ℝ} (h : (x,y,z)∈arc (a,b,t) (a,u,v)) :
    a=x := by
  obtain ⟨_,_,_,e⟩ := interp.mp h
  exact (stay ..).symm.trans (congrArg Prod.fst e)

theorem double : Iso g.raw (g.base ∪ (g.down 0 (by decide)).finish ∪
    (g.down 1 le_rfl).finish) := by
  let a := g.down 0 (by decide)
  let b := g.down 1 le_rfl
  have e : a.x≠b.x := (g.distinct (by have := g.big; omega : 0<N)).1
  have x : a.clear (g.base∪b.initial) := by
    rintro y z (m|m)
    · exact g.clear_base (by decide : 0≤1) _ _ m
    · exact (e (in_plane m).symm).elim
  have y : b.clear (g.base∪a.finish) := by
    rintro y z (m|m)
    · exact g.clear_base (le_refl 1) _ _ m
    · rcases m with (r|((r|r)|r))|r <;> exact (e (in_plane r)).elim
  have step := a.around (g.poly_base.join (.line ..)) x
  have pa : Poly a.finish :=
    .join (.join (.line ..) (.join (.join (.line ..) (.line ..)) (.line ..))) (.line ..)
  have t := b.around (g.poly_base.join pa) y
  unfold raw
  rw [union_right_comm g.base] at step
  exact step.trans (by rw [union_right_comm g.base]; exact t)

theorem all_eq (d : ℝ) :
    g.allRails d = g.middle d ∪ g.link d 0 ∪ g.link d 1 ∪ g.link d N ∪ g.link d (N+1) := by
  ext p
  simp only [allRails,middle,mem_iUnion,mem_Iic,mem_union,mem_Ico]
  have := g.big
  constructor
  · rintro ⟨i,h,w⟩
    have : 2≤ i ∧ i<N ∨ i=0 ∨ i=1 ∨ i=N ∨ i=N+1 := by omega
    rcases this with a|rfl|rfl|rfl|rfl
    · exact .inl (.inl (.inl (.inl ⟨i,a,w⟩)))
    all_goals tauto
  · rintro ((((⟨i,⟨_,_⟩,w⟩|w)|w)|w)|w) <;> refine ⟨_,?_,w⟩ <;> omega

theorem joins {i : ℕ} (h : i≤1) :
    (g.down i h).finish = g.link 0 i ∪ Gate.bridge (g.c i) (-4) (tick N) ∪
      g.link 0 (N+i) := by
  have := g.big
  have q : tick (N+i-2) = tick (N+i)-8 := by
    have t := tick_add (N+i-2) 2
    rw [Nat.sub_add_cancel (by omega),tick_two] at t
    linarith
  simp only [Gate.finish,down,link,low,high,ite_eq_left (show i<2 by omega),
    ite_eq_left (show i<N by omega),ite_eq_right (show ¬N+i<2 by omega),ite_eq_right (show ¬N+i<N by omega),
    g.back h,add_zero,sub_zero,q]
  rw [turn _ _ (tick i) (-4),turn _ _ (tick N) (tick (N+i)-8)]

theorem wrap : Iso g.raw (g.threaded 0) := by
  have u := g.double
  rw [g.joins,g.joins,Nat.add_zero] at u
  unfold threaded ends
  rw [g.all_eq]
  unfold base at u
  convert u using 1
  ac_rfl

end Loom

end
end HardPetal.Warp
