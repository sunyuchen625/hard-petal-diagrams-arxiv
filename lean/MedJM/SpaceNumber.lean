import SpaceShortcuts
import SpaceDoubling

namespace HardPetal.Space
open AmbientTriangle Flat Set Metric Filter Topology Warp CompactSphere
noncomputable section
variable {G : Type} [Group G] {A B S T : Set V} {p q : V} {r R L : ℝ}

open MedJM Petal
variable {w u v x y : Word} {N n e b : ℕ}


/-- An actual knot in the affine chart with at least one petal
representative. No minimum or move path is part of these data. -/
def Presented (A : Set V) :=
  IsCompact A ∧ ∃ w, IsPetalWord w ∧ Spherical A (curve w)

def sizes (A : Set V) :=
  {n : ℕ | ∃ w, IsPetalWord w ∧ Spherical A (curve w) ∧ w.length=n}

theorem presented (h : IsPetalWord w) : Presented (curve w) :=
  ⟨compact w,w,h,related.refl _⟩

theorem Presented.sizes_nonempty (h : Presented A) : ∃ n, n∈sizes A := by
  obtain ⟨w,v,g⟩ := h.2
  exact ⟨_,w,v,g,rfl⟩

open Classical in
def petalNumber (A : Set V) (h : Presented A) := Nat.find h.sizes_nonempty

theorem minimum (h : Presented A) :
    IsLeast (sizes A) (petalNumber A h) ∧
    ∃ w, Least w ∧ Spherical A (curve w) ∧ w.length=petalNumber A h := by
  classical
  have g : IsLeast (sizes A) (petalNumber A h) :=
    ⟨Nat.find_spec h.sizes_nonempty,fun _ => Nat.find_min' h.sizes_nonempty⟩
  obtain ⟨w,v,k,e⟩ := g.1
  refine ⟨g,w,⟨v,?_⟩,k,e⟩
  intro q u m
  rw [e]
  exact g.2 ⟨q,u,k.trans m h.1 (compact _) (compact _),rfl⟩

theorem sizes_eq (h : Presented A) (j : Presented B) (f : Spherical A B) :
    sizes A=sizes B := by
  ext r
  constructor
  · rintro ⟨w,v,k,e⟩
    exact ⟨w,v,f.symm.trans k j.1 h.1 (compact _),e⟩
  rintro ⟨w,v,k,e⟩
  exact ⟨w,v,f.trans k h.1 j.1 (compact _),e⟩

theorem invariant_number (h : Presented A) (j : Presented B) (f : Spherical A B) :
    petalNumber A h=petalNumber B j :=
  (minimum h).1.unique (by rw [sizes_eq h j f];exact (minimum j).1)

theorem minimal_length (h : Presented A) (v : IsPetalWord w) (f : Spherical A (curve w)) :
    Least w ↔ w.length=petalNumber A h := by
  obtain ⟨g,u,s,r,l⟩ := minimum h
  constructor
  · intro a
    exact le_antisymm (l ▸ a.2 u s.1 (f.symm.trans r (compact _) h.1 (compact _)))
      (g.2 ⟨_,v,f,rfl⟩)
  intro e
  exact ⟨v,fun q j k => by rw [e];exact g.2 ⟨_,j,f.trans k h.1 (compact _) (compact _),rfl⟩⟩

theorem number_valid (h : Presented A) :
    1≤petalNumber A h ∧ petalNumber A h % 2=1 := by
  obtain ⟨_,g,_,e⟩ := (minimum h).2
  rw [←e]
  exact ⟨g.1.2.1,g.1.1⟩

end
end HardPetal.Space
