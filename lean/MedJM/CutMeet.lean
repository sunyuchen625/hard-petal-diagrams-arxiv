import CutGerms

namespace HardPetal.Petal.Fill.Cut
open AmbientTriangle Vertical Warp Set Board Roof
noncomputable section
variable {n i j k : ℕ} {d : Labels} {A B C X : V} {K U D : Set V}
  {x z r t s u δ : ℝ}

namespace Germs
variable {g : Germs n}

theorem from_view (h : 1≤n) (c : 0<δ)
    (a : Loc n i δ r t) (b : Loc n j δ s u)
    (e : view (g.point i t r)=view (g.point j u s)) : i=j ∧ r=s ∧ t=u := by
  have f := view_proj n e
  rw [projection,projection] at f
  exact a.unique h g.pencil c b f

theorem tips (h : 1≤n) (a : i<2*n+1) (b : j<2*n+1) (v : Tip t) (w : Tip u)
    (e : view (g.point i t r)=view (g.point j u s)) (p : 0<r) (q : 0≤s) :
    i=j ∧ r=s ∧ t=u := by
  have f : Loc n i 1 r t := ⟨a,p,v.unit,.inr v⟩
  rcases q.eq_or_lt with l|l
  · rw [←l] at e
    have k := view_proj n e
    rw [projection,projection] at k
    exact (f.off h g.pencil zero_lt_one (k.trans (by simp [polar]))).elim
  exact from_view h zero_lt_one f ⟨b,l,w.unit,.inr w⟩ e

theorem arms_poly (g : Germs n) : Poly g.allArms :=
  .finite (finite_Iio _) fun _ _ => .join (.line ..) (.line ..)

theorem short_poly (g : Germs n) (δ : ℝ) : Poly (g.short δ) :=
  .finite (finite_Iio _) fun _ _ => .join (.line ..) (.line ..)

theorem in_arms (g : Germs n) (a : i<2*n+1) (b : Tip t)
    (s : 0≤r) (h : r≤g.reach i t) : g.point i t r∈g.allArms := by
  have u : g.point i t r∈g.endArms i t :=
    (g.arm_mem (g.pos _ a _ b)).mpr ⟨_,⟨s,h⟩,rfl⟩
  exact mem_iUnion₂.mpr ⟨i,a,by rcases b with rfl|rfl;exact .inl u;exact .inr u⟩

theorem all_mem (h : A∈g.allArms) :
    ∃ i<2*n+1, ∃ t, Tip t ∧ ∃ r∈Icc 0 (g.reach i t), A=g.point i t r := by
  obtain ⟨i,l,u⟩ := mem_iUnion₂.mp h
  rcases u with a|a
  · exact ⟨_,l,0,.inl rfl,(g.arm_mem (g.pos _ l _ (.inl rfl))).mp a⟩
  exact ⟨_,l,1,.inr rfl,(g.arm_mem (g.pos _ l _ (.inr rfl))).mp a⟩

theorem short_mem (c : 0<δ) (h : A∈g.short δ) :
    ∃ i<2*n+1, ∃ t, Tip t ∧ ∃ r∈Icc 0 δ, A=g.point i t r := by
  obtain ⟨i,l,u⟩ := mem_iUnion₂.mp h
  rcases u with a|a
  · exact ⟨_,l,0,.inl rfl,(g.arm_mem c).mp a⟩
  exact ⟨_,l,1,.inr rfl,(g.arm_mem c).mp a⟩

theorem out_ne (h : 1≤n) (a : i<2*n+1) (b : Tip t) :
    proj n (g.out i t)≠0 := by
  rw [out,projection]
  exact Loc.off h g.pencil zero_lt_one ⟨a,g.pos _ a _ b,b.unit,.inr b⟩

end Germs

end
end HardPetal.Petal.Fill.Cut
