import ConeIsotopy

/-! S3. Use the two open sides of each locally flat simple closed curve.
All hypotheses about a cut involve that single curve, independently
of the other boundary components and of the regular neighbourhood. -/
namespace HardPetal.Sphere
open Set

variable {S I : Type*} [TopologicalSpace S]

structure Cut (S : Type*) [TopologicalSpace S] where
  rim : Set S
  side : Bool → Set S
  rim_ne : rim.Nonempty
  closed : IsClosed rim
  opens : ∀ b, IsOpen (side b)
  connected : ∀ b, IsPreconnected (side b)
  disjoint : ∀ b, Disjoint (side b) (side (!b))
  partition : ∀ b, side b ∪ side (!b) = rimᶜ
  closure_side : ∀ b, closure (side b)=side b ∪ rim
  local_flat : ∀ x∈rim, ∀ V, IsOpen V → x∈V →
    ∃ W ⊆ V, IsOpen W ∧ x∈W ∧ ∀ b, IsPreconnected (W ∩ side b)

variable {U : Set S} {c : I → Cut S}

/-- The input surface is the closure of its connected open interior.
Here the frontier is written out as closure minus this open set. -/
structure Boundary (U : Set S) (c : I → Cut S) : Prop where
  opens : IsOpen U
  connected : IsConnected U
  rim : closure U \ U = ⋃ i, (c i).rim
  separate : ∀ i j, i≠j → Disjoint (c i).rim (c j).rim

theorem Cut.not_rim (a : Cut S) (b : Bool) {p : S} (h : p∈a.side b) : p∉a.rim := by
  change p∈a.rimᶜ
  rw [←a.partition b]
  exact .inl h

theorem Boundary.edge (g : Boundary U c) {i : I} {x : S} (h : x∈(c i).rim) :
    x∈closure U ∧ x∉U := by
  change x ∈ closure U \ U
  rw [g.rim]
  exact mem_iUnion.mpr ⟨i,h⟩

theorem Boundary.select (g : Boundary U c) : ∃ b : I → Bool, ∀ i, U ⊆ (c i).side (b i) := by
  obtain ⟨p,m⟩ := g.connected.nonempty
  have choose (i : I) : ∃ b, U ⊆ (c i).side b := by
    have t : U ⊆ (c i).side true ∪ (c i).side (!true) := by
      rw [(c i).partition]
      exact fun _ h r => (g.edge r).2 h
    rcases t m with k|k
    · exact ⟨true,g.connected.isPreconnected.subset_left_of_subset_union
        ((c i).opens _) ((c i).opens _) ((c i).disjoint _) t ⟨p,m,k⟩⟩
    · exact ⟨!true,g.connected.isPreconnected.subset_right_of_subset_union
        ((c i).opens _) ((c i).opens _) ((c i).disjoint _) t ⟨p,m,k⟩⟩
  exact ⟨fun i => (choose i).choose,fun i => (choose i).choose_spec⟩

variable {b : I → Bool}

def outside (c : I → Cut S) (b : I → Bool) (i : I) := (c i).side (!(b i))

theorem avoids (h : ∀ i, U ⊆ (c i).side (b i)) (i : I) :
    Disjoint (outside c b i) (closure U) := by
  refine Set.disjoint_left.mpr ?_
  intro p m v
  have z := closure_mono (h i) v
  rw [(c i).closure_side] at z
  rcases z with z|z
  · exact Set.disjoint_left.mp ((c i).disjoint (b i)) z m
  · exact (c i).not_rim _ m z

theorem Boundary.disjoint (g : Boundary U c) (h : ∀ i, U ⊆ (c i).side (b i))
    (i j : I) (d : i≠j) : Disjoint (outside c b i) (outside c b j) := by
  apply Set.disjoint_left.mpr
  intro p u v
  have cover : outside c b i ⊆ (c j).side (b j) ∪ (c j).side (!(b j)) := by
    rw [(c j).partition]
    exact fun _ m k => Set.disjoint_left.mp (avoids h i) m (g.edge k).1
  have sub : outside c b i ⊆ outside c b j := ((c i).connected _).subset_right_of_subset_union
    ((c j).opens _) ((c j).opens _) ((c j).disjoint _) cover ⟨p,u,v⟩
  obtain ⟨x,m⟩ := (c i).rim_ne
  have r : x∈closure (outside c b j) := closure_mono sub (by
    rw [outside,(c i).closure_side]; exact .inr m)
  rw [outside,(c j).closure_side] at r
  rcases r with t|t
  · exact Set.disjoint_left.mp (avoids h j) t (g.edge m).1
  · exact Set.disjoint_left.mp (g.separate _ _ d) m t

end HardPetal.Sphere
