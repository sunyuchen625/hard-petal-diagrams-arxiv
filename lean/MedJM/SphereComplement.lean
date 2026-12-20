import SphereSides

namespace HardPetal.Sphere
open Set
variable {S I : Type*} [TopologicalSpace S] [Finite I]
variable {U : Set S} {c : I → Cut S} {b : I → Bool}

def filled (U : Set S) (c : I → Cut S) (b : I → Bool) := closure U ∪ ⋃ i, outside c b i

theorem Boundary.closed_filled (g : Boundary U c) (b : I → Bool) : IsClosed (filled U c b) := by
  have e : filled U c b = closure U ∪ ⋃ i, closure (outside c b i) := by
    ext x
    simp only [filled,outside,mem_union,mem_iUnion,Cut.closure_side]
    constructor
    · rintro (m|⟨i,m⟩)
      · exact .inl m
      · exact .inr ⟨i,.inl m⟩
    · rintro (m|⟨i,m|m⟩)
      · exact .inl m
      · exact .inr ⟨i,m⟩
      · exact .inl (g.edge m).1
  rw [e]
  exact isClosed_closure.union (isClosed_iUnion_of_finite fun _ => isClosed_closure)

theorem Boundary.near (g : Boundary U c) (h : ∀ i, U ⊆ (c i).side (b i))
    (i : I) (x : S) (m : x∈(c i).rim) :
    ∃ W ⊆ filled U c b, IsOpen W ∧ x∈W := by
  classical
  let rest (j : I) := if i=j then (∅ : Set S) else (c j).rim
  have cl : IsClosed (⋃ j, rest j) := isClosed_iUnion_of_finite (fun j => by
    unfold rest; split; exact isClosed_empty; exact (c j).closed)
  have mx : x∈(⋃ j, rest j)ᶜ := by
    intro e
    obtain ⟨j,hj⟩ := mem_iUnion.mp e
    unfold rest at hj
    split at hj
    · exact hj
    · next d => exact Set.disjoint_left.mp (g.separate i j d) m hj
  obtain ⟨W,sub,oW,xW,pre⟩ := (c i).local_flat _ m _ cl.isOpen_compl mx
  have miss : W ∩ (c i).side (b i) ⊆ U ∪ (closure U)ᶜ := by
    rintro y ⟨yw,ys⟩
    by_cases yu : y∈U
    · exact .inl yu
    right
    intro t
    have yy : y∈closure U \ U := ⟨t,yu⟩
    rw [g.rim] at yy
    obtain ⟨j,mj⟩ := mem_iUnion.mp yy
    by_cases ij : i=j
    · subst j; exact (c i).not_rim _ ys mj
    exact sub yw (mem_iUnion.mpr ⟨j,by simpa [rest,ij]⟩)
  obtain ⟨y,yw,yu⟩ := mem_closure_iff.mp (g.edge m).1 W oW xW
  have sep : Disjoint U (closure U)ᶜ :=
    Set.disjoint_left.mpr (fun _ u v => v (subset_closure u))
  have inner : W ∩ (c i).side (b i) ⊆ U := (pre _).subset_left_of_subset_union
    g.opens isClosed_closure.isOpen_compl sep miss ⟨y,⟨yw,h i yu⟩,yu⟩
  refine ⟨W,?_,oW,xW⟩
  intro z zw
  by_cases r : z∈(c i).rim
  · exact .inl (g.edge r).1
  have k : z∈(c i).rimᶜ := r
  rw [←(c i).partition (b i)] at k
  rcases k with s|s
  · exact .inl (subset_closure (inner ⟨zw,s⟩))
  · exact .inr (mem_iUnion.mpr ⟨i,s⟩)

theorem Boundary.open_filled (g : Boundary U c) (h : ∀ i, U ⊆ (c i).side (b i)) :
    IsOpen (filled U c b) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro x (h₁|h₂)
  · by_cases u : x∈U
    · exact ⟨U,fun _ m => .inl (subset_closure m),g.opens,u⟩
    have front : x∈closure U \ U := ⟨h₁,u⟩
    rw [g.rim] at front
    obtain ⟨i,m⟩ := mem_iUnion.mp front
    exact g.near h i x m
  · obtain ⟨i,m⟩ := mem_iUnion.mp h₂
    exact ⟨outside c b i,fun _ v => .inr (mem_iUnion.mpr ⟨i,v⟩),(c i).opens _,m⟩

/-- Precisely the complementary disks. Each closed disk meets the
original neighbourhood in just its attaching circle. -/
theorem complement [PreconnectedSpace S] (g : Boundary U c) :
    ∃ b : I → Bool, (closure U)ᶜ = ⋃ i, outside c b i ∧
      (∀ i, closure (outside c b i) ∩ closure U=(c i).rim) ∧
      (∀ i j, i≠j → Disjoint (closure (outside c b i)) (closure (outside c b j))) := by
  obtain ⟨b,h⟩ := g.select
  obtain ⟨x,m⟩ := g.connected.nonempty
  have cl : IsClopen (filled U c b) := ⟨g.closed_filled _,g.open_filled h⟩
  have all := cl.eq_univ ⟨x,.inl (subset_closure m)⟩
  refine ⟨b,?_,?_,?_⟩
  · ext y
    constructor
    · intro z
      have v : y∈filled U c b := by rw [all]; trivial
      exact v.resolve_left z
    · intro z
      obtain ⟨i,mi⟩ := mem_iUnion.mp z
      exact fun k => Set.disjoint_left.mp (avoids h i) mi k
  · intro i
    rw [outside,(c i).closure_side]
    ext y
    exact ⟨fun ⟨r,k⟩ => r.resolve_left (fun t => Set.disjoint_left.mp (avoids h i) t k),
      fun t => ⟨.inr t,(g.edge t).1⟩⟩
  · intro i j d
    rw [outside,outside,(c i).closure_side,(c j).closure_side]
    apply Set.disjoint_left.mpr
    rintro y (u|u) (v|v)
    · exact Set.disjoint_left.mp (g.disjoint h i j d) u v
    · exact Set.disjoint_left.mp (avoids h i) u (g.edge v).1
    · exact Set.disjoint_left.mp (avoids h j) v (g.edge u).1
    · exact Set.disjoint_left.mp (g.separate i j d) u v

end HardPetal.Sphere
#print axioms HardPetal.Sphere.complement
