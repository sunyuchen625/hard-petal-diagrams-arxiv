import PetalMirror

namespace HardPetal.Petal
open AmbientTriangle Vertical Warp Set Board
noncomputable section

variable {n i j k : ℕ} {t r : ℝ} {y : Labels}

variable {p q : Word} {e : ℕ}

theorem mirror_iso (u : IsPetalWord p) (v : IsPetalWord q)
    (a : Iso (curve p) (curve q)) :
    Iso (curve (compWord p)) (curve (compWord q)) :=
  (mirror u).trans ((a.transport (compact_poly (poly_curve p)) flip_x).trans (mirror v).symm)

theorem original_iso (u : IsPetalWord p) (v : IsPetalWord q)
    (a : Iso (curve (compWord p)) (curve q)) : Iso (curve p) (curve (compWord q)) := by
  have k := mirror_iso u.compWord v a
  rwa [compWord_compWord u] at k

theorem minimal_mirror (v : Minimal p) : Minimal (compWord p) := by
  refine ⟨v.1.compWord,fun q u s => ?_⟩
  simpa using v.2 _ u.compWord (original_iso v.1 u s)

theorem mirrored (v : ExactPeak p n e) : ExactPeak (compWord p) n e := by
  obtain ⟨u,a,⟨q,m,w,l⟩,d⟩ := v
  refine ⟨u.compWord,fun s h t => ?_,⟨_,minimal_mirror m,mirror_iso u m.1 w,by simpa using l⟩,?_⟩
  · simpa using a _ h.compWord (original_iso u h t)
  intro B
  rw [compWord_length,←d]
  constructor
  · rintro ⟨s,r,t⟩
    have k := compWord_reachableBounded_mp u.compWord t
    rw [compWord_compWord u] at k
    exact ⟨_,minimal_mirror r,k⟩
  rintro ⟨s,r,t⟩
  exact ⟨_,minimal_mirror r,compWord_reachableBounded_mp u t⟩

theorem mirror_excess (v : IsPetalWord p) :
    ExactPeak p n e ↔ ExactPeak (compWord p) n e := by
  refine ⟨mirrored,fun h => ?_⟩
  have a := mirrored h
  rwa [compWord_compWord v] at a

end
end HardPetal.Petal
