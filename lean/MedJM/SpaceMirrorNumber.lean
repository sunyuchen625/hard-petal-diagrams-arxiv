import SpaceChirality

namespace HardPetal.Space
open AmbientTriangle Flat Set Metric Filter Topology Warp CompactSphere
noncomputable section
variable {G : Type} [Group G] {A B S T : Set V} {p q : V} {r R L : ℝ}

open MedJM Petal
variable {w u v x y : Word} {N n e b : ℕ}

theorem reflected_compact (a : IsCompact A) : IsCompact (flip '' A) :=
  a.image (by unfold flip;fun_prop)

theorem reflected_word (a : IsCompact A) (v : IsPetalWord w) (m : Spherical A (curve w)) :
    Spherical (flip '' A) (curve (compWord w)) :=
  m.flip.trans (mirrored v).symm (reflected_compact a)
    (reflected_compact (compact _)) (compact _)

theorem Presented.mirror (h : Presented A) : Presented (flip '' A) := by
  obtain ⟨a,w,v,m⟩ := h
  exact ⟨reflected_compact a,compWord w,v.compWord,reflected_word a v m⟩

theorem mirror_number (h : Presented A) :
    petalNumber (flip '' A) h.mirror=petalNumber A h := by
  obtain ⟨w,u,m,l⟩ := (minimum h).2
  exact ((minimal_length h.mirror u.1.compWord (reflected_word h.1 u.1 m)).mp
    u.mirror).symm.trans ((compWord_length w).trans l)

theorem Presented.through (h : Presented A) (k : IsCompact B) (g : Spherical A B) :
    Presented B := by
  obtain ⟨a,w,v,m⟩ := h
  exact ⟨k,w,v,g.symm.trans m k a (compact _)⟩

theorem via_mirror (h : Presented A) (k : IsCompact B) (g : Spherical (flip '' A) B) :
    ∃ j : Presented B, petalNumber B j = petalNumber A h := by
  have u := h.mirror.through k g
  exact ⟨u,(invariant_number h.mirror u g).symm.trans (mirror_number h)⟩

end
end HardPetal.Space
