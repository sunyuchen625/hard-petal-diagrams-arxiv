import CapPainted

namespace HardPetal.Petal.Fill
open AmbientTriangle Vertical Warp Set Board
noncomputable section
variable {n i j k : ℕ} {t r : ℝ} {y : Labels} {A B C : V} {F U D E : Set V}

variable {a b : V}

theorem view_proj (n : ℕ) (p : view a=view b) : proj n a=proj n b := by
  simp only [view,Prod.mk.injEq] at p
  simp [proj,p.1,p.2]

theorem on_beam (b : a∈beam n (slope n) (plain y) i) :
    ∃ t∈Icc (0:ℝ) 1, proj n a=ray n i 1 t ∧ a.2.1=blend t (y i) (y (i+1)) := by
  obtain ⟨t,u,v,k⟩ := (on_rim n i y a).mp b
  exact ⟨t,⟨u,v⟩,k⟩

theorem distinct (h : 1≤n) (l : i<2*n+1) (y : Labels) :
    view (L n (slope n) (plain y) i)≠view (R n (slope n) (plain y) i) := by
  intro p
  have a : proj n (L n (slope n) (plain y) i)=ray n i 1 0 := by
    simp [proj,ray,tip,Fan.outerX,Fan.outerZ,blend,L,fan]
  have b : proj n (R n (slope n) (plain y) i)=ray n i 1 1 := by
    simp [proj,ray,tip,Fan.outerX,Fan.outerZ,blend,R,fan]
  have e := radial h l l zero_lt_one zero_lt_one le_rfl zero_le_one zero_le_one le_rfl
    (a.symm.trans ((view_proj n p).trans b))
  exact zero_ne_one e.2.2

theorem edge_apart (h : 1≤n) (l : i<2*n+1) (g : j<2*n+1) (e : i≠j) (y : Labels) :
    Disjoint (view '' beam n (slope n) (plain y) i)
      (view '' beam n (slope n) (plain y) j) := by
  apply disjoint_left.mpr
  rintro _ ⟨u,a,rfl⟩ ⟨v,b,q⟩
  obtain ⟨t,⟨k,m⟩,s,_⟩ := on_beam a
  obtain ⟨r,⟨c,f⟩,p,_⟩ := on_beam b
  exact e (radial h l g zero_lt_one zero_lt_one k m c f
    (s.symm.trans ((view_proj n q.symm).trans p))).1

theorem on_spoke (b : a∈spoke n (slope n) (plain y) i) :
    ∃ r∈Icc (0:ℝ) 1, ∃ t : ℝ, (t=0 ∨ t=1) ∧ proj n a=ray n i r t ∧
      a.2.1=blend t (y i) (y (i+1)) := by
  rcases b with c|c
  · obtain ⟨r,l,u,p,v⟩ := (ray_at n (y i) ((fan n).a i) ((fan n).u i) a).mp c
    exact ⟨r,⟨l,u⟩,0,.inl rfl,by simp [p,ray,tip,Fan.outerX,Fan.outerZ,blend],
      by simp [v,blend]⟩
  obtain ⟨r,l,u,p,v⟩ := (ray_at n (y (i+1)) ((fan n).b i) ((fan n).v i) a).mp c
  exact ⟨r,⟨l,u⟩,1,.inr rfl,by simp [p,ray,tip,Fan.outerX,Fan.outerZ,blend],
    by simp [v,blend]⟩

theorem edge_touch (h : 1≤n) (l : i<2*n+1) (y : Labels) :
    Seam (beam n (slope n) (plain y) i) (spokeSet n (slope n) (plain y))
      {L n (slope n) (plain y) i,R n (slope n) (plain y) i} := by
  intro x u z v e
  obtain ⟨j,g,w⟩ := mem_iUnion₂.mp v
  obtain ⟨r,⟨m,_⟩,k,d,a,b⟩ := on_spoke w
  obtain ⟨t,⟨c,f⟩,p,q⟩ := on_beam u
  have s := p.symm.trans ((view_proj n e).trans a)
  have o : 0<r := m.lt_of_ne (by rintro rfl;exact ray_ne h l zero_lt_one t (s.trans (ray_zero ..)))
  have d' : k∈Icc (0:ℝ) 1 := by rcases d with rfl|rfl <;> simp
  obtain ⟨rfl,_,rfl⟩ := radial h l g zero_lt_one o c f d'.1 d'.2 s
  refine ⟨Prod.ext (congrArg Prod.snd e) (Prod.ext (q.trans b.symm) (congrArg Prod.fst e)),?_⟩
  simp only [proj,ray,tip,Fan.outerX,Fan.outerZ,Prod.mk.injEq,one_mul,sub_left_inj] at p
  rcases d with rfl|rfl
  · left
    simp [p.1,p.2,q,L,plain,fan,blend,Prod.ext_iff]
  right
  simp [p.1,p.2,q,R,plain,fan,blend,Prod.ext_iff]

/-- The concrete curve has such data. The cuts are its outer edges. -/
def standard (h : 1≤n) (y : Labels) : Drawing n y (display n y) where
  frame := Frame.id
  d := slope n
  pencil := pencil n
  paint := plain y
  order := fun _ _ _ _ => Iff.rfl
  chain := beam n (slope n) (plain y)
  disk := beam n (slope n) (plain y)
  fills := by
    intro i l
    rw [Frame.id_apply,Frame.id_apply]
    exact .edge (distinct h l y)
  apart := fun _ l _ g e => edge_apart h l g e y
  touch := by
    intro i l
    rw [show Frame.id.apply=id from funext Frame.id_apply,image_id]
    exact edge_touch h l y
  trace := by
    rw [show Frame.id.apply=id from funext Frame.id_apply,image_id]
    exact (canonical ..).symm

end
end HardPetal.Petal.Fill
