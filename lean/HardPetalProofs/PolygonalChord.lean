import Regularized

namespace PetalProjection
open ReturnGrid AmbientTriangle Set
noncomputable section

/-! ### General 3D affine triangle chart and elementary triangle move -/

private def dot3 (u v : Space) : ℝ :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

private def cross3 (u v : Space) : Space :=
  (u.2.1 * v.2.2 - u.2.2 * v.2.1, u.2.2 * v.1 - u.1 * v.2.2, u.1 * v.2.1 - u.2.1 * v.1)

private def det3 (u v w : Space) : ℝ := dot3 (cross3 u v) w

private theorem affinePL (a b c e : ℝ) :
    PL (fun u : AmbientTriangle.W => a + b * u.2.1 + c * u.2.2.1 + e * u.2.2.2) :=
  (((PL.c a).add (PL.x.scale b)).add (PL.y.scale c)).add (PL.z.scale e)

/-- Closed triangle as convex combinations of three points in `ℝ³`. -/
def convexTri (A B C : Space) : Set Space :=
  {p | ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
    p = α • A + β • B + γ • C}

/-- General invertible 3D affine chart `q ↦ M + q.1•v₁ + q.2.1•v₂ + q.2.2•v₃`. -/
def linear3Chart (M v₁ v₂ v₃ : Space) (hd : det3 v₁ v₂ v₃ ≠ 0) : Chart := by
  let c₁ : Space := cross3 v₂ v₃
  let c₂ : Space := cross3 v₃ v₁
  let c₃ : Space := cross3 v₁ v₂
  let d : ℝ := det3 v₁ v₂ v₃
  let fwd (q : Space) : Space :=
    (M.1 + v₁.1 * q.1 + v₂.1 * q.2.1 + v₃.1 * q.2.2,
     M.2.1 + v₁.2.1 * q.1 + v₂.2.1 * q.2.1 + v₃.2.1 * q.2.2,
     M.2.2 + v₁.2.2 * q.1 + v₂.2.2 * q.2.1 + v₃.2.2 * q.2.2)
  let inv (p : Space) : Space :=
    ((-dot3 c₁ M / d) + (c₁.1 / d) * p.1 + (c₁.2.1 / d) * p.2.1 + (c₁.2.2 / d) * p.2.2,
     (-dot3 c₂ M / d) + (c₂.1 / d) * p.1 + (c₂.2.1 / d) * p.2.1 + (c₂.2.2 / d) * p.2.2,
     (-dot3 c₃ M / d) + (c₃.1 / d) * p.1 + (c₃.2.1 / d) * p.2.1 + (c₃.2.2 / d) * p.2.2)
  refine spatialChart inv fwd ?_ ?_ ?_ ?_
  · intro p
    rcases p with ⟨px, py, pz⟩; rcases M with ⟨mx, my, mz⟩
    rcases v₁ with ⟨u1, u2, u3⟩; rcases v₂ with ⟨w1, w2, w3⟩; rcases v₃ with ⟨z1, z2, z3⟩
    have hd0 : d ≠ 0 := hd
    apply Prod.ext
    · dsimp only [fwd, inv]; field_simp [hd0]; dsimp only [d, det3, dot3, cross3, c₁, c₂, c₃]; ring
    · apply Prod.ext
      · dsimp only [fwd, inv]; field_simp [hd0]; dsimp only [d, det3, dot3, cross3, c₁, c₂, c₃]; ring
      · dsimp only [fwd, inv]; field_simp [hd0]; dsimp only [d, det3, dot3, cross3, c₁, c₂, c₃]; ring
  · intro q
    rcases q with ⟨qx, qy, qz⟩; rcases M with ⟨mx, my, mz⟩
    rcases v₁ with ⟨u1, u2, u3⟩; rcases v₂ with ⟨w1, w2, w3⟩; rcases v₃ with ⟨z1, z2, z3⟩
    have hd0 : d ≠ 0 := hd
    apply Prod.ext
    · dsimp only [fwd, inv]; field_simp [hd0]; dsimp only [d, det3, dot3, cross3, c₁, c₂, c₃]; ring
    · apply Prod.ext
      · dsimp only [fwd, inv]; field_simp [hd0]; dsimp only [d, det3, dot3, cross3, c₁, c₂, c₃]; ring
      · dsimp only [fwd, inv]; field_simp [hd0]; dsimp only [d, det3, dot3, cross3, c₁, c₂, c₃]; ring
  · exact ⟨PL.time, affinePL _ _ _ _, affinePL _ _ _ _, affinePL _ _ _ _⟩
  · exact ⟨PL.time, affinePL _ _ _ _, affinePL _ _ _ _, affinePL _ _ _ _⟩

private theorem triangle_det_ne_zero (A B C : Space)
    (hnc : dot3 (cross3 (B - A) (C - A)) (cross3 (B - A) (C - A)) ≠ 0) :
    det3 ((1 / 2 : ℝ) • (B - A)) (C - (1 / 2 : ℝ) • (A + B)) (cross3 (B - A) (C - A)) ≠ 0 := by
  have hdet : det3 ((1 / 2 : ℝ) • (B - A)) (C - (1 / 2 : ℝ) • (A + B)) (cross3 (B - A) (C - A)) =
      (1 / 2 : ℝ) * dot3 (cross3 (B - A) (C - A)) (cross3 (B - A) (C - A)) := by
    rcases A with ⟨ax, ay, az⟩; rcases B with ⟨bx, by_, bz⟩; rcases C with ⟨cx, cy, cz⟩
    simp only [det3, dot3, cross3, Prod.smul_mk, Prod.mk_add_mk, Prod.mk_sub_mk, smul_eq_mul]
    ring
  rw [hdet]
  exact mul_ne_zero (by norm_num) hnc

/-- Explicit affine chart mapping the triangle `(A, B, C)` onto `AmbientTriangle.triangle`,
    with base `A — B` on `baseArc` and roof `A — C — B` on `roofArc`. -/
def triangleChart (A B C : Space) (hnc : dot3 (cross3 (B - A) (C - A)) (cross3 (B - A) (C - A)) ≠ 0) :
    Chart :=
  linear3Chart ((1 / 2 : ℝ) • (A + B)) ((1 / 2 : ℝ) • (B - A))
    (C - (1 / 2 : ℝ) • (A + B)) (cross3 (B - A) (C - A)) (triangle_det_ne_zero A B C hnc)

private theorem linear3Chart_symm_apply (M v₁ v₂ v₃ : Space) (hd : det3 v₁ v₂ v₃ ≠ 0) (q : Space) :
    (linear3Chart M v₁ v₂ v₃ hd).map.symm q =
      (M.1 + v₁.1 * q.1 + v₂.1 * q.2.1 + v₃.1 * q.2.2,
       M.2.1 + v₁.2.1 * q.1 + v₂.2.1 * q.2.1 + v₃.2.1 * q.2.2,
       M.2.2 + v₁.2.2 * q.1 + v₂.2.2 * q.2.1 + v₃.2.2 * q.2.2) := rfl

private theorem triangleChart_symm_apply (A B C : Space)
    (hnc : dot3 (cross3 (B - A) (C - A)) (cross3 (B - A) (C - A)) ≠ 0) (x y : ℝ) :
    (triangleChart A B C hnc).map.symm (x, y, 0) =
      ((1 - x - y) / 2) • A + ((1 + x - y) / 2) • B + y • C := by
  unfold triangleChart
  rw [linear3Chart_symm_apply]
  rcases A with ⟨ax, ay, az⟩; rcases B with ⟨bx, by_, bz⟩; rcases C with ⟨cx, cy, cz⟩
  apply Prod.ext
  · simp only [Prod.smul_mk, Prod.mk_add_mk, Prod.mk_sub_mk, smul_eq_mul]; ring
  · apply Prod.ext <;>
      (simp only [Prod.smul_mk, Prod.mk_add_mk, Prod.mk_sub_mk, smul_eq_mul]; ring)

private theorem triangleChart_base (A B C : Space)
    (hnc : dot3 (cross3 (B - A) (C - A)) (cross3 (B - A) (C - A)) ≠ 0) :
    (triangleChart A B C hnc).map ⁻¹' baseArc = segment ℝ A B := by
  let ch := triangleChart A B C hnc
  ext p
  rw [mem_preimage, segment_eq_image]
  constructor
  · rintro ⟨hx, hy, hz⟩
    have hp : p = ch.map.symm ((ch.map p).1, 0, 0) := by
      have h1 : ch.map p = ((ch.map p).1, 0, 0) := Prod.ext rfl (Prod.ext hy hz)
      rw [← h1, ch.map.symm_apply_apply]
    rw [hp, triangleChart_symm_apply]
    have hx' := abs_le.mp hx
    refine ⟨(1 + (ch.map p).1) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    rcases A with ⟨ax, ay, az⟩; rcases B with ⟨bx, by_, bz⟩; rcases C with ⟨cx, cy, cz⟩
    apply Prod.ext
    · simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]; ring
    · apply Prod.ext <;> (simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]; ring)
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have hpt : (1 - t) • A + t • B = ch.map.symm (2 * t - 1, 0, 0) := by
      rw [triangleChart_symm_apply]
      rcases A with ⟨ax, ay, az⟩; rcases B with ⟨bx, by_, bz⟩; rcases C with ⟨cx, cy, cz⟩
      apply Prod.ext
      · simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]; ring
      · apply Prod.ext <;> (simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]; ring)
    change ch.map ((1 - t) • A + t • B) ∈ baseArc
    rw [hpt, ch.map.apply_symm_apply]
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, rfl, rfl⟩

private theorem triangleChart_roof (A B C : Space)
    (hnc : dot3 (cross3 (B - A) (C - A)) (cross3 (B - A) (C - A)) ≠ 0) :
    (triangleChart A B C hnc).map ⁻¹' roofArc = segment ℝ A C ∪ segment ℝ C B := by
  let ch := triangleChart A B C hnc
  ext p
  rw [mem_preimage, mem_union, segment_eq_image, segment_eq_image]
  constructor
  · rintro ⟨hx, hy, hz⟩
    have hp : p = ch.map.symm ((ch.map p).1, 1 - |(ch.map p).1|, 0) := by
      have h1 : ch.map p = ((ch.map p).1, 1 - |(ch.map p).1|, 0) := Prod.ext rfl (Prod.ext hy hz)
      rw [← h1, ch.map.symm_apply_apply]
    rw [hp, triangleChart_symm_apply]
    have hx' := abs_le.mp hx
    rcases le_total (ch.map p).1 0 with hle | hge
    · left
      rw [abs_of_nonpos hle]
      refine ⟨1 + (ch.map p).1, ⟨by linarith, by linarith⟩, ?_⟩
      rcases A with ⟨ax, ay, az⟩; rcases B with ⟨bx, by_, bz⟩; rcases C with ⟨cx, cy, cz⟩
      apply Prod.ext
      · simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]; ring
      · apply Prod.ext <;> (simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]; ring)
    · right
      rw [abs_of_nonneg hge]
      refine ⟨(ch.map p).1, ⟨by linarith, by linarith⟩, ?_⟩
      rcases A with ⟨ax, ay, az⟩; rcases B with ⟨bx, by_, bz⟩; rcases C with ⟨cx, cy, cz⟩
      apply Prod.ext
      · simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]; ring
      · apply Prod.ext <;> (simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]; ring)
  · rintro (⟨t, ⟨ht0, ht1⟩, rfl⟩ | ⟨t, ⟨ht0, ht1⟩, rfl⟩)
    · have hpt : (1 - t) • A + t • C = ch.map.symm (t - 1, t, 0) := by
        rw [triangleChart_symm_apply]
        rcases A with ⟨ax, ay, az⟩; rcases B with ⟨bx, by_, bz⟩; rcases C with ⟨cx, cy, cz⟩
        apply Prod.ext
        · simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]; ring
        · apply Prod.ext <;> (simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]; ring)
      change ch.map ((1 - t) • A + t • C) ∈ roofArc
      rw [hpt, ch.map.apply_symm_apply]
      refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, ?_, rfl⟩
      rw [abs_of_nonpos (by linarith : t - 1 ≤ 0)]; ring
    · have hpt : (1 - t) • C + t • B = ch.map.symm (t, 1 - t, 0) := by
        rw [triangleChart_symm_apply]
        rcases A with ⟨ax, ay, az⟩; rcases B with ⟨bx, by_, bz⟩; rcases C with ⟨cx, cy, cz⟩
        apply Prod.ext
        · simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]; ring
        · apply Prod.ext <;> (simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]; ring)
      change ch.map ((1 - t) • C + t • B) ∈ roofArc
      rw [hpt, ch.map.apply_symm_apply]
      refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, ?_, rfl⟩
      rw [abs_of_nonneg ht0]

/-- Elementary 3D polyhedral PL triangle move replacing `AC ∪ CB` by `AB` relative to `carriers L`. -/
theorem triangleMove (A B C : Space)
    (hnc : dot3 (cross3 (B - A) (C - A)) (cross3 (B - A) (C - A)) ≠ 0)
    (L : List (Space × Space))
    (hclear : ∀ p ∈ carriers L, p ∈ convexTri A B C → p = A ∨ p = B) :
    ∃ h : RelMove (carriers L) (segment ℝ A C ∪ segment ℝ C B) (segment ℝ A B),
      PolyhedralMap h.H ∧ PolyhedralMap h.H.symm := by
  let ch := triangleChart A B C hnc
  have hclear' : ∀ p ∈ carriers L, ch.map p ∈ triangle → |(ch.map p).1| = 1 := by
    intro p hp ⟨hx, hz, hy0, hy1⟩
    have hpt : p = ch.map.symm ((ch.map p).1, (ch.map p).2.1, 0) := by
      have h1 : ch.map p = ((ch.map p).1, (ch.map p).2.1, 0) := Prod.ext rfl (Prod.ext rfl hz)
      rw [← h1, ch.map.symm_apply_apply]
    have htri : p ∈ convexTri A B C := by
      refine ⟨(1 - (ch.map p).1 - (ch.map p).2.1) / 2,
        (1 + (ch.map p).1 - (ch.map p).2.1) / 2, (ch.map p).2.1,
        ?_, ?_, hy0, by ring, ?_⟩
      · have := le_abs_self (ch.map p).1; linarith
      · have := neg_le_abs (ch.map p).1; linarith
      · conv_lhs => rw [hpt, triangleChart_symm_apply]
    rcases hclear p hp htri with hpA | hpB
    · have hA : A = ch.map.symm (-1, 0, 0) := by
        rw [triangleChart_symm_apply]
        rcases A with ⟨ax, ay, az⟩; rcases B with ⟨bx, by_, bz⟩; rcases C with ⟨cx, cy, cz⟩
        apply Prod.ext
        · simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]; ring
        · apply Prod.ext <;> (simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]; ring)
      rw [hpA, hA, ch.map.apply_symm_apply]; norm_num
    · have hB : B = ch.map.symm (1, 0, 0) := by
        rw [triangleChart_symm_apply]
        rcases A with ⟨ax, ay, az⟩; rcases B with ⟨bx, by_, bz⟩; rcases C with ⟨cx, cy, cz⟩
        apply Prod.ext
        · simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]; ring
        · apply Prod.ext <;> (simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]; ring)
      rw [hpB, hB, ch.map.apply_symm_apply]; norm_num
  obtain ⟨h0⟩ := chartMove ch L hclear'
  have h := h0.flip
  rw [triangleChart_base, triangleChart_roof] at h
  exact ⟨h, h.forward.polyhedral, h.backward.polyhedral⟩

/-! ### Finite segment decomposition outside the local `δ`-square -/

def allValidTags (b : Branch) (l : Layout) : List Tag :=
  let n := l.n.toNat
  (List.range n).map (fun j => Tag.av (j : ℤ)) ++
  (List.range (n - 1)).map (fun j => Tag.ah (j : ℤ)) ++
  (if b = .minus then [Tag.topOld] else []) ++
  [.topArm, .outerOne, .toeOne, .lowerArm, .neckOne] ++
  (List.range n).map (fun j => Tag.bh (j : ℤ)) ++
  (List.range (n - 1)).map (fun j => Tag.bv (j : ℤ)) ++
  [.neckTwo, .upperArm, .toeTwo, .outerTwo, .floorRight, .floorLeft]

private theorem mem_allValidTags {k : ℤ} (hk : 1 ≤ k) (b : Branch) (j : Tag) :
    j ∈ allValidTags b (layout k b) ↔ valid b (layout k b) j := by
  have hn : 2 ≤ (layout k b).n := by cases b <;> simp [layout] <;> omega
  have htoNat : (((layout k b).n.toNat : ℤ)) = (layout k b).n := Int.toNat_of_nonneg (by omega)
  cases j with
  | av m | bh m =>
    cases b <;>
      (simp [allValidTags, valid]; constructor
       · rintro ⟨r, hr, rfl⟩; omega
       · intro ⟨h0, hlt⟩; exact ⟨m.toNat, by omega, (Int.toNat_of_nonneg h0).symm⟩)
  | ah m | bv m =>
    cases b <;>
      (simp [allValidTags, valid]; constructor
       · rintro ⟨r, hr, rfl⟩; omega
       · intro ⟨h0, hlt⟩; exact ⟨m.toNat, by omega, (Int.toNat_of_nonneg h0).symm⟩)
  | topOld =>
    cases b <;> simp [allValidTags, valid]
  | topArm | outerOne | toeOne | lowerArm | neckOne
  | neckTwo | upperArm | toeTwo | outerTwo | floorRight | floorLeft =>
    cases b <;> simp [allValidTags, valid]

/-- The four polygonal vertices `A, C, D, E` of the clipped arc at vertex `i`. -/
def joinA (b : Branch) (l : Layout) (i : Tag) : Space :=
  let e := edge b l i; let f := edge b l (prev b l i)
  atZ (ray (xy e.a) (direction f) (-delta)) f.b.z

def joinC (b : Branch) (l : Layout) (i : Tag) : Space :=
  let e := edge b l i; let f := edge b l (prev b l i)
  atZ (planar (xy e.a)) f.b.z

def joinD (b : Branch) (l : Layout) (i : Tag) : Space :=
  let e := edge b l i
  atZ (planar (xy e.a)) e.a.z

def joinE (b : Branch) (l : Layout) (i : Tag) : Space :=
  let e := edge b l i
  atZ (ray (xy e.a) (direction e) delta) e.a.z

/-- Finite list of closed straight segments forming the terminal diagram outside `innerOpen p`. -/
def outsideSegments (b : Branch) (l : Layout) (i : Tag) : List (Space × Space) :=
  let tags := allValidTags b l
  let otherEdges := (tags.filter fun j => decide (j ≠ i ∧ j ≠ prev b l i)).map fun j =>
    (point (edge b l j).a, point (edge b l j).b)
  let otherSpacers := (tags.filter fun j => decide (j ≠ i)).map fun j =>
    (point (spacer b l j).a, point (spacer b l j).b)
  let e := edge b l i
  let f := edge b l (prev b l i)
  (point f.a, joinA b l i) :: (joinE b l i, point e.b) :: (otherEdges ++ otherSpacers)

private theorem pieceA_eq_segment (p : XY) (a d : Dir) (z : ℝ) :
    pieceA p a d z '' Icc (-1) 0 = segment ℝ (atZ (ray p a (-delta)) z) (atZ (planar p) z) := by
  rw [segment_eq_image]
  ext q
  constructor
  · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
    refine ⟨u + 1, ⟨by linarith, by linarith⟩, ?_⟩
    apply Prod.ext
    · dsimp [pieceA, liftPoint, lc, atZ, ray, planar]; ring
    · apply Prod.ext
      · dsimp [pieceA, liftPoint, lc, atZ, ray, planar]; ring
      · dsimp [pieceA, liftPoint, lc, atZ, ray, planar]; ring
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨t - 1, ⟨by linarith, by linarith⟩, ?_⟩
    apply Prod.ext
    · dsimp [pieceA, liftPoint, lc, atZ, ray, planar]; ring
    · apply Prod.ext
      · dsimp [pieceA, liftPoint, lc, atZ, ray, planar]; ring
      · dsimp [pieceA, liftPoint, lc, atZ, ray, planar]; ring

private theorem pieceB_eq_segment (p : XY) (a d : Dir) (z Z : ℝ) :
    pieceB p a d z Z '' Icc 0 1 = segment ℝ (atZ (planar p) z) (atZ (planar p) Z) := by
  rw [segment_eq_image]
  ext q
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨w, hw, ?_⟩
    apply Prod.ext
    · dsimp [pieceB, liftPoint, lc, atZ, planar]; ring
    · apply Prod.ext
      · dsimp [pieceB, liftPoint, lc, atZ, planar]; ring
      · dsimp [pieceB, liftPoint, lc, atZ, planar]; ring
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t, ht, ?_⟩
    apply Prod.ext
    · dsimp [pieceB, liftPoint, lc, atZ, planar]; ring
    · apply Prod.ext
      · dsimp [pieceB, liftPoint, lc, atZ, planar]; ring
      · dsimp [pieceB, liftPoint, lc, atZ, planar]; ring

private theorem pieceC_eq_segment (p : XY) (a d : Dir) (Z : ℝ) :
    pieceC p a d Z '' Icc 0 1 = segment ℝ (atZ (planar p) Z) (atZ (ray p d delta) Z) := by
  rw [segment_eq_image]
  ext q
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨v, hv, ?_⟩
    apply Prod.ext
    · dsimp [pieceC, liftPoint, lc, atZ, ray, planar]; ring
    · apply Prod.ext
      · dsimp [pieceC, liftPoint, lc, atZ, ray, planar]; ring
      · dsimp [pieceC, liftPoint, lc, atZ, ray, planar]; ring
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t, ht, ?_⟩
    apply Prod.ext
    · dsimp [pieceC, liftPoint, lc, atZ, ray, planar]; ring
    · apply Prod.ext
      · dsimp [pieceC, liftPoint, lc, atZ, ray, planar]; ring
      · dsimp [pieceC, liftPoint, lc, atZ, ray, planar]; ring

theorem patch_zero_eq_segments (b : Branch) (l : Layout) (i : Tag) :
    patch b l i 0 '' Icc 0 1 =
      segment ℝ (joinA b l i) (joinC b l i) ∪
      segment ℝ (joinC b l i) (joinD b l i) ∪
      segment ℝ (joinD b l i) (joinE b l i) := by
  change localCurve _ _ _ _ _ 0 '' Icc 0 1 = _
  rw [initialImage, germ, pieceA_eq_segment, pieceB_eq_segment, pieceC_eq_segment]
  rfl

private theorem ray_sub_segment {e : Edge} {s₀ s₁ : ℝ} (hs : s₀ ≤ s₁) (q : Space) :
    q ∈ segment ℝ (atZ (ray (xy e.a) (direction e) s₀) e.a.z)
        (atZ (ray (xy e.a) (direction e) s₁) e.a.z) ↔
      ∃ s ∈ Icc s₀ s₁, q = atZ (ray (xy e.a) (direction e) s) e.a.z := by
  rw [segment_eq_image]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨(1 - t) * s₀ + t * s₁, ⟨by nlinarith, by nlinarith⟩, ?_⟩
    apply Prod.ext
    · dsimp [atZ, ray]; ring
    · apply Prod.ext
      · dsimp [atZ, ray]; ring
      · dsimp [atZ]; ring
  · rintro ⟨s, ⟨h0, h1⟩, rfl⟩
    rcases hs.eq_or_lt with rfl | hlt
    · have hs' : s = s₀ := le_antisymm h1 h0
      subst hs'
      refine ⟨0, by norm_num, ?_⟩
      apply Prod.ext
      · dsimp [atZ, ray]; ring
      · apply Prod.ext
        · dsimp [atZ, ray]; ring
        · dsimp [atZ]; ring
    · refine ⟨(s - s₀) / (s₁ - s₀), ⟨div_nonneg (by linarith) (by linarith),
        (div_le_one (by linarith)).mpr (by linarith)⟩, ?_⟩
      have hne : s₁ - s₀ ≠ 0 := by linarith
      apply Prod.ext
      · dsimp [atZ, ray]; field_simp [hne]; ring
      · apply Prod.ext
        · dsimp [atZ, ray]; field_simp [hne]; ring
        · dsimp [atZ]; field_simp [hne]; ring

private theorem edge_eq_segment {k : ℤ} (hk : 1 ≤ k) (b : Branch) {j : Tag}
    (hj : valid b (layout k b) j) :
    rectangle (edge b (layout k b) j) = segment ℝ (point (edge b (layout k b) j).a) (point (edge b (layout k b) j).b) := by
  have ha := axial hk b j hj
  have aa : axisAligned (edge b (layout k b) j) :=
    ha.2.elim (fun h => Or.inr (Or.inl ⟨h.1, ha.1⟩)) (fun h => Or.inr (Or.inr ⟨h.1, ha.1⟩))
  ext q
  exact (axisBox aa q).symm

private theorem spacer_eq_segment {k : ℤ} (hk : 1 ≤ k) (b : Branch) {j : Tag}
    (hj : valid b (layout k b) j) :
    rectangle (spacer b (layout k b) j) =
      segment ℝ (point (spacer b (layout k b) j).a) (point (spacer b (layout k b) j).b) := by
  have hcn := (neighbors hk b j hj).2.2.2.2
  have aa : axisAligned (spacer b (layout k b) j) :=
    Or.inl ⟨congrArg Prod.fst hcn, congrArg Prod.snd hcn⟩
  ext q
  exact (axisBox aa q).symm

/-- Exact decomposition of the terminal knot into `outsideSegments` and the local patch at `i`. -/
theorem terminal_decomp {k : ℤ} (hk : 1 ≤ k) (b : Branch) (i : Tag) (hi : valid b (layout k b) i) :
    let l := layout k b
    diagram b l (finalStage b) =
      carriers (outsideSegments b l i) ∪ patch b l i 0 '' Icc 0 1 := by
  let l := layout k b
  let e := edge b l i
  let f := edge b l (prev b l i)
  let p := xy e.a
  have nb := neighbors hk b i hi
  have cn : xy f.b = p := nb.2.2.2.2
  have ea := axial hk b i hi
  have fa := axial hk b (prev b l i) nb.1
  have hLe : (1 : ℝ) ≤ lengthXY e := by exact_mod_cast (lengthData ea.2).1
  have hLf : (1 : ℝ) ≤ lengthXY f := by exact_mod_cast (lengthData fa.2).1
  have hpa : point e.a = atZ (ray (xy e.a) (direction e) 0) e.a.z := by
    apply Prod.ext <;> [simp [point, atZ, ray, xy]; (apply Prod.ext <;> simp [point, atZ, ray, xy])]
  have hpb : point e.b = atZ (ray (xy e.a) (direction e) (lengthXY e)) e.a.z := by
    obtain ⟨_, hx, hy⟩ := lengthData ea.2
    apply Prod.ext
    · dsimp [point, atZ, ray, xy]; exact hx
    · apply Prod.ext
      · dsimp [point, atZ, ray, xy]; exact hy
      · dsimp [point, atZ]; exact_mod_cast ea.1.symm
  have hfa : point f.a = atZ (ray (xy f.a) (direction f) 0) f.a.z := by
    apply Prod.ext <;> [simp [point, atZ, ray, xy]; (apply Prod.ext <;> simp [point, atZ, ray, xy])]
  have hjA : joinA b l i = atZ (ray (xy f.a) (direction f) ((lengthXY f : ℝ) - delta)) f.a.z := by
    have hray : ray (xy f.a) (direction f) ((lengthXY f : ℝ) - delta) =
        ray p (direction f) (-delta) := by
      rw [rayEnd fa.2, cn]; congr 1; ring
    have hz : (f.b.z : ℝ) = f.a.z := by exact_mod_cast fa.1.symm
    change atZ (ray p (direction f) (-delta)) f.b.z = _
    rw [← hray, hz]
  have hjE : joinE b l i = atZ (ray (xy e.a) (direction e) delta) e.a.z := rfl
  have hclip_f : ∀ q, q ∈ segment ℝ (point f.a) (joinA b l i) ↔
      ∃ s ∈ Icc (0 : ℝ) ((lengthXY f : ℝ) - delta), q = atZ (ray (xy f.a) (direction f) s) f.a.z := by
    intro q; rw [hfa, hjA, ray_sub_segment (by unfold delta; linarith)]
  have hclip_e : ∀ q, q ∈ segment ℝ (joinE b l i) (point e.b) ↔
      ∃ s ∈ Icc delta (lengthXY e : ℝ), q = atZ (ray (xy e.a) (direction e) s) e.a.z := by
    intro q; rw [hjE, hpb, ray_sub_segment (by unfold delta; linarith)]
  dsimp only
  ext q
  constructor
  · intro hq
    by_cases hin : proj q ∈ inner p
    · right; rw [terminalPatch hk b i hi]; exact ⟨hq, hin⟩
    · left
      obtain ⟨j, hj, hvis | hsp⟩ := (terminalCarrier hk b q).mp hq
      · by_cases hji : j = i
        · subst j
          obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := (edgeParam ea.1 ea.2 q).mp hvis
          have hs_gt : delta < s := by
            by_contra hle; push Not at hle
            exact hin ((ray_inner p (direction e) s).mpr ⟨by unfold delta; linarith, hle⟩)
          refine ⟨(joinE b l i, point e.b), ?_, ?_⟩
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · exact (hclip_e _).mpr ⟨s, ⟨hs_gt.le, hs1⟩, rfl⟩
        · by_cases hjp : j = prev b l i
          · subst j
            obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := (edgeParam fa.1 fa.2 q).mp hvis
            have hs_lt : s < (lengthXY f : ℝ) - delta := by
              by_contra hge; push Not at hge
              have hray : ray (xy f.a) (direction f) s = ray p (direction f) (s - lengthXY f) := by
                rw [← cn]; exact rayEnd fa.2 s
              have : proj (atZ (ray (xy f.a) (direction f) s) f.a.z) ∈ inner p := by
                change ray (xy f.a) (direction f) s ∈ inner p
                rw [hray, ray_inner]; unfold delta at hge ⊢; constructor <;> linarith
              exact hin this
            refine ⟨(point f.a, joinA b l i), List.mem_cons_self, ?_⟩
            exact (hclip_f _).mpr ⟨s, ⟨hs0, hs_lt.le⟩, rfl⟩
          · refine ⟨(point (edge b l j).a, point (edge b l j).b), ?_, ?_⟩
            · simp only [outsideSegments, List.mem_cons, List.mem_append, List.mem_map,
                List.mem_filter, decide_eq_true_eq]
              right; right; left
              exact ⟨j, ⟨(mem_allValidTags hk b j).mpr hj, hji, hjp⟩, rfl⟩
            · rwa [← edge_eq_segment hk b hj]
      · have hji : j ≠ i := by
          intro h; subst j
          have hsh := spacerShadow hk b i hi hsp
          apply hin; rw [hsh]; simp [inner, p, e, l, xy, delta]
        refine ⟨(point (spacer b l j).a, point (spacer b l j).b), ?_, ?_⟩
        · simp only [outsideSegments, List.mem_cons, List.mem_append, List.mem_map,
            List.mem_filter, decide_eq_true_eq]
          right; right; right
          exact ⟨j, ⟨(mem_allValidTags hk b j).mpr hj, hji⟩, rfl⟩
        · rwa [← spacer_eq_segment hk b hj]
  · rintro (⟨seg, hseg, hq⟩ | hq)
    · simp only [outsideSegments, List.mem_cons, List.mem_append, List.mem_map,
        List.mem_filter, decide_eq_true_eq] at hseg
      rcases hseg with rfl | rfl | ⟨j, ⟨hj, _, _⟩, rfl⟩ | ⟨j, ⟨hj, _⟩, rfl⟩
      · obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := (hclip_f q).mp hq
        exact (terminalCarrier hk b _).mpr ⟨prev b l i, nb.1, Or.inl <|
          (edgeParam fa.1 fa.2 _).mpr ⟨s, ⟨hs0, by unfold delta at hs1; linarith⟩, rfl⟩⟩
      · obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := (hclip_e q).mp hq
        exact (terminalCarrier hk b _).mpr ⟨i, hi, Or.inl <|
          (edgeParam ea.1 ea.2 _).mpr ⟨s, ⟨by unfold delta at hs0; linarith, hs1⟩, rfl⟩⟩
      · have hj' := (mem_allValidTags hk b j).mp hj
        exact (terminalCarrier hk b q).mpr ⟨j, hj', Or.inl ((edge_eq_segment hk b hj').symm ▸ hq)⟩
      · have hj' := (mem_allValidTags hk b j).mp hj
        exact (terminalCarrier hk b q).mpr ⟨j, hj', Or.inr ((spacer_eq_segment hk b hj').symm ▸ hq)⟩
    · rw [terminalPatch hk b i hi] at hq
      exact hq.1

/-- Every point of `outsideSegments` projecting into the closed `δ`-square is `A` or `E`. -/
theorem outside_meets_inner {k : ℤ} (hk : 1 ≤ k) (b : Branch) (i : Tag)
    (hi : valid b (layout k b) i) {q : Space}
    (hq : q ∈ carriers (outsideSegments b (layout k b) i))
    (hin : proj q ∈ inner (xy (edge b (layout k b) i).a)) :
    q = joinA b (layout k b) i ∨ q = joinE b (layout k b) i := by
  let l := layout k b
  let e := edge b l i
  let f := edge b l (prev b l i)
  let p := xy e.a
  have nb := neighbors hk b i hi
  have cn : xy f.b = p := nb.2.2.2.2
  have ea := axial hk b i hi
  have fa := axial hk b (prev b l i) nb.1
  have hLe : (1 : ℝ) ≤ lengthXY e := by exact_mod_cast (lengthData ea.2).1
  have hLf : (1 : ℝ) ≤ lengthXY f := by exact_mod_cast (lengthData fa.2).1
  obtain ⟨seg, hseg, hmem⟩ := hq
  simp only [outsideSegments, List.mem_cons, List.mem_append, List.mem_map,
    List.mem_filter, decide_eq_true_eq] at hseg
  rcases hseg with rfl | rfl | ⟨j, ⟨hj, hji, hjp⟩, rfl⟩ | ⟨j, ⟨hj, hji⟩, rfl⟩
  · left
    have hfa : point f.a = atZ (ray (xy f.a) (direction f) 0) f.a.z := by
      apply Prod.ext <;> [simp [point, atZ, ray, xy]; (apply Prod.ext <;> simp [point, atZ, ray, xy])]
    have hjA : joinA b l i = atZ (ray (xy f.a) (direction f) ((lengthXY f : ℝ) - delta)) f.a.z := by
      have hray : ray (xy f.a) (direction f) ((lengthXY f : ℝ) - delta) =
          ray p (direction f) (-delta) := by
        rw [rayEnd fa.2, cn]; congr 1; ring
      have hz : (f.b.z : ℝ) = f.a.z := by exact_mod_cast fa.1.symm
      change atZ (ray p (direction f) (-delta)) f.b.z = _
      rw [← hray, hz]
    rw [hfa, hjA, ray_sub_segment (by unfold delta; linarith)] at hmem
    obtain ⟨s, ⟨_, hs1⟩, rfl⟩ := hmem
    have hray : ray (xy f.a) (direction f) s = ray p (direction f) (s - lengthXY f) := by
      rw [← cn]; exact rayEnd fa.2 s
    change ray (xy f.a) (direction f) s ∈ inner p at hin
    rw [hray, ray_inner] at hin
    have hseq : s = (lengthXY f : ℝ) - delta := by linarith
    rw [hseq, hjA]
  · right
    have hpb : point e.b = atZ (ray (xy e.a) (direction e) (lengthXY e)) e.a.z := by
      obtain ⟨_, hx, hy⟩ := lengthData ea.2
      apply Prod.ext
      · dsimp [point, atZ, ray, xy]; exact hx
      · apply Prod.ext
        · dsimp [point, atZ, ray, xy]; exact hy
        · dsimp [point, atZ]; exact_mod_cast ea.1.symm
    change q ∈ segment ℝ (atZ (ray (xy e.a) (direction e) delta) e.a.z) (point e.b) at hmem
    rw [hpb, ray_sub_segment (by unfold delta; linarith)] at hmem
    obtain ⟨s, ⟨hs0, _⟩, rfl⟩ := hmem
    change ray (xy e.a) (direction e) s ∈ inner p at hin
    rw [ray_inner] at hin
    have hseq : s = delta := le_antisymm hin.2 hs0
    rw [hseq]; rfl
  · exfalso
    have hj' := (mem_allValidTags hk b j).mp hj
    have hrect : q ∈ rectangle (edge b l j) := (edge_eq_segment hk b hj').symm ▸ hmem
    have hsh : proj q ∈ shadow (edge b l j) := ⟨hrect.1, hrect.2.1⟩
    rcases onlyIncident hk b hi hj' (inner_sub _ hin) hsh with rfl | rfl
    · exact hji rfl
    · exact hjp rfl
  · exfalso
    have hj' := (mem_allValidTags hk b j).mp hj
    have hrect : q ∈ rectangle (spacer b l j) := (spacer_eq_segment hk b hj').symm ▸ hmem
    have hsh := spacerShadow hk b j hj' hrect
    have hn : proj q ∈ square (xy (edge b l j).a) := by
      rw [hsh]; norm_num [square, planar, xy, l]
    exact Set.disjoint_left.mp (boxesDisjoint hk b hi hj' (Ne.symm hji)) (inner_sub _ hin) hn

/-! ### Projection bounds and non-collinearity of the local triangles -/

private theorem convex_lc_inner (p : XY) (a d : Dir) {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hsum : u + v ≤ 1) :
    lc p a d (-delta * u) (delta * v) ∈ inner p := by
  have hd : 0 ≤ delta := by norm_num [delta]
  cases a <;> cases d <;> simp only [lc, inner, vx, vy, mem_ofPred_eq, abs_le] <;>
    (repeat' apply And.intro) <;> nlinarith

private theorem tri_ACD_proj (p : XY) (a d : Dir) (z₀ z₁ : ℝ) {q : Space}
    (hq : q ∈ convexTri (atZ (ray p a (-delta)) z₀) (atZ (planar p) z₁) (atZ (planar p) z₀)) :
    ∃ α ∈ Icc (0 : ℝ) 1, proj q = lc p a d (-delta * α) 0 := by
  obtain ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩ := hq
  refine ⟨α, ⟨hα, by linarith⟩, ?_⟩
  apply Prod.ext
  · dsimp [proj, atZ, ray, planar, lc]; linear_combination (p.1 : ℝ) * hsum
  · dsimp [proj, atZ, ray, planar, lc]; linear_combination (p.2 : ℝ) * hsum

private theorem tri_ADE_proj (p : XY) (a d : Dir) (z₀ z₁ : ℝ) {q : Space}
    (hq : q ∈ convexTri (atZ (ray p a (-delta)) z₀) (atZ (ray p d delta) z₁) (atZ (planar p) z₁)) :
    proj q ∈ inner p := by
  obtain ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩ := hq
  have hproj : proj (α • atZ (ray p a (-delta)) z₀ + β • atZ (ray p d delta) z₁ +
      γ • atZ (planar p) z₁) = lc p a d (-delta * α) (delta * β) := by
    apply Prod.ext
    · dsimp [proj, atZ, ray, planar, lc]; linear_combination (p.1 : ℝ) * hsum
    · dsimp [proj, atZ, ray, planar, lc]; linear_combination (p.2 : ℝ) * hsum
  rw [hproj]
  exact convex_lc_inner p a d hα hβ (by linarith)

private theorem cross_ACD_ne_zero (p : XY) (a : Dir) {z₀ z₁ : ℝ} (hz : z₀ ≠ z₁) :
    let A := atZ (ray p a (-delta)) z₀
    let C := atZ (planar p) z₀
    let D := atZ (planar p) z₁
    dot3 (cross3 (D - A) (C - A)) (cross3 (D - A) (C - A)) ≠ 0 := by
  have hz' : z₁ - z₀ ≠ 0 := sub_ne_zero.mpr hz.symm
  cases a <;>
    (dsimp [dot3, cross3, atZ, ray, planar, vx, vy, delta]; intro h; nlinarith [sq_pos_of_ne_zero hz'])

private theorem cross_ADE_ne_zero (p : XY) (a d : Dir) {z₀ z₁ : ℝ} (hz : z₀ ≠ z₁) :
    let A := atZ (ray p a (-delta)) z₀
    let D := atZ (planar p) z₁
    let E := atZ (ray p d delta) z₁
    dot3 (cross3 (E - A) (D - A)) (cross3 (E - A) (D - A)) ≠ 0 := by
  have hz' : z₁ - z₀ ≠ 0 := sub_ne_zero.mpr hz.symm
  cases a <;> cases d <;>
    (dsimp [dot3, cross3, atZ, ray, planar, vx, vy, delta]; intro h; nlinarith [sq_pos_of_ne_zero hz'])

private theorem cross_ACE_ne_zero (p : XY) {a d : Dir} (hne : a ≠ d) (hnb : d ≠ opposite a) (z : ℝ) :
    let A := atZ (ray p a (-delta)) z
    let C := atZ (planar p) z
    let E := atZ (ray p d delta) z
    dot3 (cross3 (E - A) (C - A)) (cross3 (E - A) (C - A)) ≠ 0 := by
  cases a <;> cases d <;> simp_all [opposite, dot3, cross3, atZ, ray, planar, vx, vy, delta]

private theorem straight_join_eq_chord (p : XY) (a : Dir) (z : ℝ) :
    let A := atZ (ray p a (-delta)) z
    let C := atZ (planar p) z
    let E := atZ (ray p a delta) z
    segment ℝ A C ∪ segment ℝ C C ∪ segment ℝ C E = segment ℝ A E := by
  dsimp only
  ext q
  rw [mem_union, mem_union, segment_eq_image, segment_eq_image, segment_eq_image, segment_eq_image]
  constructor
  · rintro ((⟨t, ⟨ht0, ht1⟩, rfl⟩ | ⟨t, _, rfl⟩) | ⟨t, ⟨ht0, ht1⟩, rfl⟩)
    · refine ⟨t / 2, ⟨by linarith, by linarith⟩, ?_⟩
      apply Prod.ext <;> [ (dsimp [atZ, ray, planar]; ring);
        (apply Prod.ext <;> (dsimp [atZ, ray, planar]; ring)) ]
    · refine ⟨1 / 2, by norm_num, ?_⟩
      apply Prod.ext <;> [ (dsimp [atZ, ray, planar]; ring);
        (apply Prod.ext <;> (dsimp [atZ, ray, planar]; ring)) ]
    · refine ⟨(1 + t) / 2, ⟨by linarith, by linarith⟩, ?_⟩
      apply Prod.ext <;> [ (dsimp [atZ, ray, planar]; ring);
        (apply Prod.ext <;> (dsimp [atZ, ray, planar]; ring)) ]
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    rcases le_total t (1 / 2) with hle | hge
    · left; left
      refine ⟨2 * t, ⟨by linarith, by linarith⟩, ?_⟩
      apply Prod.ext <;> [ (dsimp [atZ, ray, planar]; ring);
        (apply Prod.ext <;> (dsimp [atZ, ray, planar]; ring)) ]
    · right
      refine ⟨2 * t - 1, ⟨by linarith, by linarith⟩, ?_⟩
      apply Prod.ext <;> [ (dsimp [atZ, ray, planar]; ring);
        (apply Prod.ext <;> (dsimp [atZ, ray, planar]; ring)) ]

/-! ### Main polygonal chord replacement theorem (2 moves / 1 move / 0 moves) -/

private theorem polygonalChordReplace_aux (p : XY) (a d : Dir) (z₀ z₁ : ℝ)
    (hnb : d ≠ opposite a) (L : List (Space × Space))
    (hmeet : ∀ q ∈ carriers L, proj q ∈ inner p →
      q = atZ (ray p a (-delta)) z₀ ∨ q = atZ (ray p d delta) z₁) :
    let A := atZ (ray p a (-delta)) z₀
    let C := atZ (planar p) z₀
    let D := atZ (planar p) z₁
    let E := atZ (ray p d delta) z₁
    ∃ h : RelMove (carriers L) (segment ℝ A C ∪ segment ℝ C D ∪ segment ℝ D E) (segment ℝ A E),
      PolyhedralMap h.H ∧ PolyhedralMap h.H.symm := by
  dsimp only
  set A := atZ (ray p a (-delta)) z₀
  set C := atZ (planar p) z₀
  set D := atZ (planar p) z₁
  set E := atZ (ray p d delta) z₁
  by_cases hz : z₀ = z₁
  · subst hz
    have hCD : C = D := rfl
    by_cases had : a = d
    · subst had
      have heq : segment ℝ A C ∪ segment ℝ C D ∪ segment ℝ D E = segment ℝ A E :=
        straight_join_eq_chord p a z₀
      let idMove : RelMove (carriers L) (segment ℝ A C ∪ segment ℝ C D ∪ segment ℝ D E) (segment ℝ A E) :=
        { H := Homeomorph.refl AmbientTriangle.W
          level := fun _ => rfl
          forward := ⟨PL.time, PL.x, PL.y, PL.z⟩
          backward := ⟨PL.time, PL.x, PL.y, PL.z⟩
          start := fun _ => rfl
          fixed := fun _ _ _ => rfl
          finish := by rw [heq]; simp }
      exact ⟨idMove, idMove.forward.polyhedral, idMove.backward.polyhedral⟩
    · have hnc : dot3 (cross3 (E - A) (C - A)) (cross3 (E - A) (C - A)) ≠ 0 :=
        cross_ACE_ne_zero p had hnb z₀
      have hclear : ∀ q ∈ carriers L, q ∈ convexTri A E C → q = A ∨ q = E := fun q hq htri =>
        hmeet q hq (tri_ADE_proj p a d z₀ z₀ htri)
      obtain ⟨h1, hf1, hb1⟩ := triangleMove A E C hnc L hclear
      have hdom : segment ℝ A C ∪ segment ℝ C D ∪ segment ℝ D E = segment ℝ A C ∪ segment ℝ C E := by
        rw [← hCD, segment_same]
        ext q; simp only [mem_union, mem_singleton_iff]
        constructor
        · rintro ((h | rfl) | h)
          · exact Or.inl h
          · exact Or.inl (right_mem_segment ℝ A C)
          · exact Or.inr h
        · rintro (h | h)
          · exact Or.inl (Or.inl h)
          · exact Or.inr h
      rw [hdom]
      exact ⟨h1, hf1, hb1⟩
  · have hnc1 : dot3 (cross3 (D - A) (C - A)) (cross3 (D - A) (C - A)) ≠ 0 :=
      cross_ACD_ne_zero p a hz
    have hclear1 : ∀ q ∈ carriers ((D, E) :: L), q ∈ convexTri A D C → q = A ∨ q = D := by
      intro q hq htri
      obtain ⟨α, ⟨hα0, hα1⟩, hproj⟩ := tri_ACD_proj p a d z₀ z₁ htri
      have hread_le : readAlong p a d (proj q) ≤ 0 := by
        rw [hproj, read_lc p hnb]; unfold delta; linarith
      obtain ⟨seg, hseg, hmem⟩ := hq
      rw [List.mem_cons] at hseg
      rcases hseg with rfl | hsegL
      · right
        rw [segment_eq_image] at hmem
        obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hmem
        have hproj_de : proj ((1 - t) • D + t • E) = lc p a d 0 (delta * t) := by
          apply Prod.ext
          · dsimp [proj, D, E, atZ, planar, ray, lc]; ring
          · dsimp [proj, D, E, atZ, planar, ray, lc]; ring
        rw [hproj_de, read_lc p hnb] at hread_le
        have ht_zero : t = 0 := by unfold delta at hread_le; linarith
        subst ht_zero
        simp
      · have hin : proj q ∈ inner p := by
          rw [hproj, ← mul_zero delta]; exact convex_lc_inner p a d hα0 (le_refl 0) (by linarith)
        rcases hmeet q ⟨seg, hsegL, hmem⟩ hin with rfl | rfl
        · exact Or.inl rfl
        · exfalso
          have hprojE : proj E = lc p a d 0 delta := by
            apply Prod.ext <;> dsimp [proj, E, atZ, ray, lc] <;> ring
          rw [hprojE, read_lc p hnb] at hread_le
          unfold delta at hread_le; linarith
    obtain ⟨h1, _, _⟩ := triangleMove A D C hnc1 ((D, E) :: L) hclear1
    have hsub : carriers L ⊆ carriers ((D, E) :: L) := fun q ⟨seg, hs, hm⟩ =>
      ⟨seg, List.mem_cons_of_mem _ hs, hm⟩
    have hDE_sub : segment ℝ D E ⊆ carriers ((D, E) :: L) := fun q hq =>
      ⟨(D, E), List.mem_cons_self, hq⟩
    let m1 : RelMove (carriers L) (segment ℝ A C ∪ segment ℝ C D ∪ segment ℝ D E)
        (segment ℝ A D ∪ segment ℝ D E) :=
      { H := h1.H
        level := h1.level
        forward := h1.forward
        backward := h1.backward
        start := h1.start
        fixed := fun t q hq => h1.fixed t q (hsub hq)
        finish := by
          rw [Set.image_union, h1.finish]
          congr 1
          exact (Set.image_congr fun q hq => congrArg Prod.snd (h1.fixed 1 q (hDE_sub hq))).trans
            (Set.image_id _) }
    have hnc2 : dot3 (cross3 (E - A) (D - A)) (cross3 (E - A) (D - A)) ≠ 0 :=
      cross_ADE_ne_zero p a d hz
    have hclear2 : ∀ q ∈ carriers L, q ∈ convexTri A E D → q = A ∨ q = E := fun q hq htri =>
      hmeet q hq (tri_ADE_proj p a d z₀ z₁ htri)
    obtain ⟨m2, _, _⟩ := triangleMove A E D hnc2 L hclear2
    let m := m1.comp m2
    exact ⟨m, m.forward.polyhedral, m.backward.polyhedral⟩

/-- Replacing the clipped join arc `ACDE` by its chord `AE` via elementary polyhedral
    PL ambient triangle moves fixing the rest of the terminal diagram:
    two moves when `z₀ ≠ z₁`, one move at an equal-height corner, and none at a straight join. -/
theorem polygonalChordReplace {k : ℤ} (hk : 1 ≤ k) (b : Branch) (i : Tag)
    (hi : valid b (layout k b) i) :
    let l := layout k b
    ∃ h : RelMove (carriers (outsideSegments b l i))
        (patch b l i 0 '' Icc 0 1) (segment ℝ (joinA b l i) (joinE b l i)),
      PolyhedralMap h.H ∧ PolyhedralMap h.H.symm := by
  dsimp only
  rw [patch_zero_eq_segments]
  exact polygonalChordReplace_aux
    (xy (edge b (layout k b) i).a)
    (direction (edge b (layout k b) (prev b (layout k b) i)))
    (direction (edge b (layout k b) i))
    ((edge b (layout k b) (prev b (layout k b) i)).b.z : ℝ)
    ((edge b (layout k b) i).a.z : ℝ)
    (noBacktrack hk b i hi)
    (outsideSegments b (layout k b) i)
    (fun _ hq hin => outside_meets_inner hk b i hi hq hin)

/-- Manuscript-coordinate version of the polygonal chord replacement, transported via `manuscriptChart`. -/
theorem manuscriptChordReplace {k : ℤ} (hk : 1 ≤ k) (b : Branch) (i : Tag)
    (hi : valid b (layout k b) i) :
    let l := layout k b
    let M := manuscriptChart.map
    ∃ h : RelMove (M '' carriers (outsideSegments b l i))
        (M '' (patch b l i 0 '' Icc 0 1)) (M '' segment ℝ (joinA b l i) (joinE b l i)),
      PolyhedralMap h.H ∧ PolyhedralMap h.H.symm := by
  obtain ⟨h, _, _⟩ := polygonalChordReplace hk b i hi
  let g := h.transport manuscriptChart
  exact ⟨g, g.forward.polyhedral, g.backward.polyhedral⟩

/-! ### Planar isotopy inside the `δ`-square between the projected chord and `B(s)` -/

/-- Linear homotopy in the projection plane from the chord `A'E'` to the smooth arc `B(s)`. -/
def chordToRounding (p : XY) (a d : Dir) (t s : ℝ) : Plane :=
  let chord := lc p a d (-delta * (1 - s)) (delta * s)
  ((1 - t) * chord.1 + t * (rounding p a d s).1,
   (1 - t) * chord.2 + t * (rounding p a d s).2)

theorem chordToRounding_continuous (p : XY) (a d : Dir) :
    Continuous (fun q : ℝ × ℝ => chordToRounding p a d q.1 q.2) := by
  dsimp [chordToRounding, rounding, lc, leftC, rightC]
  exact Continuous.prodMk (by fun_prop) (by fun_prop)

theorem chordToRounding_ends (p : XY) (a d : Dir) (t : ℝ) :
    chordToRounding p a d t 0 = ray p a (-delta) ∧
    chordToRounding p a d t 1 = ray p d delta := by
  constructor <;> (apply Prod.ext <;> dsimp [chordToRounding, rounding, lc, leftC, rightC, ray] <;> ring)

theorem chordToRounding_at_zero (p : XY) (a d : Dir) (s : ℝ) :
    chordToRounding p a d 0 s = (1 - s) • ray p a (-delta) + s • ray p d delta := by
  apply Prod.ext <;> dsimp [chordToRounding, rounding, lc, ray] <;> ring

theorem chordToRounding_at_one (p : XY) (a d : Dir) (s : ℝ) :
    chordToRounding p a d 1 s = rounding p a d s := by
  apply Prod.ext <;> dsimp [chordToRounding] <;> ring

theorem chordToRounding_read (p : XY) {a d : Dir} (hnb : d ≠ opposite a) (t s : ℝ) :
    readAlong p a d (chordToRounding p a d t s) = delta * (2 * s - 1) := by
  have heq : chordToRounding p a d t s =
      lc p a d ((1 - t) * (-delta * (1 - s)) + t * leftC s) ((1 - t) * (delta * s) + t * rightC s) := by
    apply Prod.ext <;> dsimp [chordToRounding, rounding, lc] <;> ring
  rw [heq, read_lc p hnb]
  dsimp [leftC, rightC]; ring

theorem chordToRounding_inj (p : XY) {a d : Dir} (hnb : d ≠ opposite a) (t : ℝ) :
    Function.Injective (chordToRounding p a d t) := by
  intro s₁ s₂ h
  have hr := congrArg (readAlong p a d) h
  simp only [chordToRounding_read p hnb, delta] at hr
  linarith

theorem chordToRounding_inside (p : XY) (a d : Dir) {t s : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    chordToRounding p a d t s ∈ inner p := by
  have heq : chordToRounding p a d t s =
      lc p a d (-delta * ((1 - t) * (1 - s) + t * (1 - s) ^ 2))
               (delta * ((1 - t) * s + t * s ^ 2)) := by
    apply Prod.ext <;> dsimp [chordToRounding, rounding, lc, leftC, rightC] <;> ring
  rw [heq]
  have ht0 := ht.1; have ht1 := ht.2; have hs0 := hs.1; have hs1 := hs.2
  have hu : 0 ≤ (1 - t) * (1 - s) + t * (1 - s) ^ 2 := by nlinarith [sq_nonneg (1 - s)]
  have hv : 0 ≤ (1 - t) * s + t * s ^ 2 := by nlinarith [sq_nonneg s]
  have hsum : (1 - t) * (1 - s) + t * (1 - s) ^ 2 + ((1 - t) * s + t * s ^ 2) ≤ 1 := by
    nlinarith [mul_nonneg hs0 (sub_nonneg.mpr hs1)]
  exact convex_lc_inner p a d hu hv hsum

end
end PetalProjection

#print axioms PetalProjection.triangleMove
#print axioms PetalProjection.terminal_decomp
#print axioms PetalProjection.polygonalChordReplace
#print axioms PetalProjection.manuscriptChordReplace
#print axioms PetalProjection.chordToRounding_inj
#print axioms PetalProjection.chordToRounding_inside
