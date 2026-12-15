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

/-- For `0 < s < 1`, the planar homotopy `chordToRounding` stays strictly inside `innerOpen p`. -/
theorem chordToRounding_inside_open (p : XY) {a d : Dir} (hnb : d ≠ opposite a) {t s : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hs : s ∈ Ioo (0 : ℝ) 1) :
    chordToRounding p a d t s ∈ innerOpen p := by
  have heq : chordToRounding p a d t s =
      lc p a d (-delta * ((1 - t) * (1 - s) + t * (1 - s) ^ 2))
               (delta * ((1 - t) * s + t * s ^ 2)) := by
    apply Prod.ext <;> dsimp [chordToRounding, rounding, lc, leftC, rightC] <;> ring
  rw [heq]
  set u := (1 - t) * (1 - s) + t * (1 - s) ^ 2
  set v := (1 - t) * s + t * s ^ 2
  have ht0 := ht.1; have ht1 := ht.2; have hs0 := hs.1; have hs1 := hs.2
  have hu_fac : u = (1 - s) * (1 - t * s) := by dsimp [u]; ring
  have hv_fac : v = s * (1 - t * (1 - s)) := by dsimp [v]; ring
  have hu0 : 0 < u := by rw [hu_fac]; exact mul_pos (by linarith) (by nlinarith)
  have hv0 : 0 < v := by rw [hv_fac]; exact mul_pos hs0 (by nlinarith)
  have hts : 0 ≤ t * s := mul_nonneg ht0 hs0.le
  have ht1s : 0 ≤ t * (1 - s) := mul_nonneg ht0 (by linarith)
  have hu1 : u < 1 := by rw [hu_fac]; nlinarith
  have hv1 : v < 1 := by rw [hv_fac]; nlinarith
  have hdiff : v - u = 2 * s - 1 := by dsimp [u, v]; ring
  cases a <;> cases d <;>
    (try exact (hnb rfl).elim) <;>
    (simp only [lc, innerOpen, vx, vy, delta, mem_ofPred_eq, abs_lt]; (repeat' apply And.intro) <;> linarith)

/-! ### Global composition of polygonal chord replacements across all joins (Section S3) -/

/-- Clipped interior segments of all edges outside the local `δ`-squares. -/
def clippedEdges (b : Branch) (l : Layout) : List (Space × Space) :=
  (allValidTags b l).map fun j => (joinE b l j, joinA b l (next b l j))

/-- The three straight segments forming the unreplaced join corner `A–C–D–E` at `j`. -/
def joinSegs (b : Branch) (l : Layout) (j : Tag) : List (Space × Space) :=
  [(joinA b l j, joinC b l j), (joinC b l j, joinD b l j), (joinD b l j, joinE b l j)]

/-- Globally chord-replaced polygonal representative of the terminal diagram. -/
def chordDiagram (b : Branch) (l : Layout) : Set Space :=
  {q | (q ∈ diagram b l (finalStage b) ∧ outside b l (proj q)) ∨
       ∃ i, valid b l i ∧ q ∈ segment ℝ (joinA b l i) (joinE b l i)}

private def stageSegs (b : Branch) (l : Layout) (done todo : List Tag) : List (Space × Space) :=
  clippedEdges b l ++ done.map (fun j => (joinA b l j, joinE b l j)) ++ todo.flatMap (joinSegs b l)

private theorem carriers_joinSegs (b : Branch) (l : Layout) (j : Tag) :
    carriers (joinSegs b l j) = patch b l j 0 '' Icc 0 1 := by
  rw [patch_zero_eq_segments]
  ext q
  simp only [carriers, joinSegs, mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false,
    mem_union]
  constructor
  · rintro ⟨seg, rfl | rfl | rfl, hq⟩
    · exact Or.inl (Or.inl hq)
    · exact Or.inl (Or.inr hq)
    · exact Or.inr hq
  · rintro ((hq | hq) | hq)
    · exact ⟨_, Or.inl rfl, hq⟩
    · exact ⟨_, Or.inr (Or.inl rfl), hq⟩
    · exact ⟨_, Or.inr (Or.inr rfl), hq⟩

private def tagKind : Tag → ℕ
  | .av _ => 0
  | .ah _ => 1
  | .topOld => 2
  | .topArm => 3
  | .outerOne => 4
  | .toeOne => 5
  | .lowerArm => 6
  | .neckOne => 7
  | .bh _ => 8
  | .bv _ => 9
  | .neckTwo => 10
  | .upperArm => 11
  | .toeTwo => 12
  | .outerTwo => 13
  | .floorRight => 14
  | .floorLeft => 15

private theorem nodup_append_kind {l₁ l₂ : List Tag} (h1 : l₁.Nodup) (h2 : l₂.Nodup) (k : ℕ)
    (hk1 : ∀ x ∈ l₁, tagKind x < k) (hk2 : ∀ y ∈ l₂, k ≤ tagKind y) : (l₁ ++ l₂).Nodup :=
  List.nodup_append.mpr ⟨h1, h2, fun x hx y hy hxy => by
    subst hxy; have := hk1 x hx; have := hk2 x hy; omega⟩

private theorem flatMap_pure_eq_map {α β} (g : α → β) :
    ∀ l : List α, (do let a ← l; pure (g a)) = l.map g
  | [] => rfl
  | a :: t => by
    change [g a] ++ (do let x ← t; pure (g x)) = g a :: t.map g
    rw [flatMap_pure_eq_map g t]
    rfl

private theorem nodup_map_nat_int (f : ℤ → Tag) (hf : Function.Injective f) (m : ℕ) :
    ((List.range m).map fun j => f (j : ℤ)).Nodup := by
  have hcast : ((List.range m).map (fun a : ℕ => (a : ℤ))).Nodup :=
    List.Nodup.map (fun _ _ h => Int.ofNat.inj h) List.nodup_range
  change (List.map f (do let a ← List.range m; pure (a : ℤ))).Nodup
  rw [flatMap_pure_eq_map]
  exact hcast.map hf

private theorem allValidTags_nodup (b : Branch) (l : Layout) : (allValidTags b l).Nodup := by
  let n := l.n.toNat
  let g0 := (List.range n).map fun j => Tag.av (j : ℤ)
  let g1 := (List.range (n - 1)).map fun j => Tag.ah (j : ℤ)
  let g2 : List Tag := if b = .minus then [.topOld] else []
  let g3 : List Tag := [.topArm, .outerOne, .toeOne, .lowerArm, .neckOne]
  let g4 := (List.range n).map fun j => Tag.bh (j : ℤ)
  let g5 := (List.range (n - 1)).map fun j => Tag.bv (j : ℤ)
  let g6 : List Tag := [.neckTwo, .upperArm, .toeTwo, .outerTwo, .floorRight, .floorLeft]
  change (g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6).Nodup
  have h0 : g0.Nodup := nodup_map_nat_int Tag.av (fun _ _ h => Tag.av.inj h) _
  have h1 : g1.Nodup := nodup_map_nat_int Tag.ah (fun _ _ h => Tag.ah.inj h) _
  have h2 : g2.Nodup := by cases b <;> decide
  have h3 : g3.Nodup := by decide
  have h4 : g4.Nodup := nodup_map_nat_int Tag.bh (fun _ _ h => Tag.bh.inj h) _
  have h5 : g5.Nodup := nodup_map_nat_int Tag.bv (fun _ _ h => Tag.bv.inj h) _
  have h6 : g6.Nodup := by decide
  have k0 : ∀ x ∈ g0, tagKind x = 0 := by intro x hx; rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; rfl
  have k1 : ∀ x ∈ g1, tagKind x = 1 := by intro x hx; rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; rfl
  have k2 : ∀ x ∈ g2, tagKind x = 2 := by intro x hx; cases b <;> simp [g2] at hx; subst hx; rfl
  have k3 : ∀ x ∈ g3, 3 ≤ tagKind x ∧ tagKind x < 8 := by
    intro x hx; simp only [g3, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide
  have k4 : ∀ x ∈ g4, tagKind x = 8 := by intro x hx; rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; rfl
  have k5 : ∀ x ∈ g5, tagKind x = 9 := by intro x hx; rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; rfl
  have k6 : ∀ x ∈ g6, 10 ≤ tagKind x := by
    intro x hx; simp only [g6, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have h01 : (g0 ++ g1).Nodup := nodup_append_kind h0 h1 1
    (fun x hx => by rw [k0 x hx]; decide) (fun y hy => by rw [k1 y hy])
  have h02 : (g0 ++ g1 ++ g2).Nodup := nodup_append_kind h01 h2 2
    (fun x hx => by rcases List.mem_append.mp hx with h | h <;> [rw [k0 x h]; rw [k1 x h]] <;> decide)
    (fun y hy => by rw [k2 y hy])
  have h03 : (g0 ++ g1 ++ g2 ++ g3).Nodup := nodup_append_kind h02 h3 3
    (fun x hx => by
      rcases List.mem_append.mp hx with h | h
      · rcases List.mem_append.mp h with h | h <;> [rw [k0 x h]; rw [k1 x h]] <;> decide
      · rw [k2 x h]; decide)
    (fun y hy => (k3 y hy).1)
  have h04 : (g0 ++ g1 ++ g2 ++ g3 ++ g4).Nodup := nodup_append_kind h03 h4 8
    (fun x hx => by
      rcases List.mem_append.mp hx with h | h
      · rcases List.mem_append.mp h with h | h
        · rcases List.mem_append.mp h with h | h <;> [rw [k0 x h]; rw [k1 x h]] <;> decide
        · rw [k2 x h]; decide
      · exact (k3 x h).2)
    (fun y hy => by rw [k4 y hy])
  have h05 : (g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5).Nodup := nodup_append_kind h04 h5 9
    (fun x hx => by
      rcases List.mem_append.mp hx with h | h
      · rcases List.mem_append.mp h with h | h
        · rcases List.mem_append.mp h with h | h
          · rcases List.mem_append.mp h with h | h <;> [rw [k0 x h]; rw [k1 x h]] <;> decide
          · rw [k2 x h]; decide
        · exact Nat.lt_trans (k3 x h).2 (by decide)
      · rw [k4 x h]; decide)
    (fun y hy => by rw [k5 y hy])
  exact nodup_append_kind h05 h6 10
    (fun x hx => by
      rcases List.mem_append.mp hx with h | h
      · rcases List.mem_append.mp h with h | h
        · rcases List.mem_append.mp h with h | h
          · rcases List.mem_append.mp h with h | h
            · rcases List.mem_append.mp h with h | h <;> [rw [k0 x h]; rw [k1 x h]] <;> decide
            · rw [k2 x h]; decide
          · exact Nat.lt_trans (k3 x h).2 (by decide)
        · rw [k4 x h]; decide
      · rw [k5 x h]; decide)
    k6

private theorem joinA_next_eq {k : ℤ} (hk : 1 ≤ k) (b : Branch) {j : Tag}
    (hj : valid b (layout k b) j) :
    joinA b (layout k b) (next b (layout k b) j) =
      atZ (ray (xy (edge b (layout k b) j).a) (direction (edge b (layout k b) j))
        ((lengthXY (edge b (layout k b) j) : ℝ) - delta)) (edge b (layout k b) j).a.z := by
  let l := layout k b; let e := edge b l j
  have nbj := neighbors hk b j hj
  have hnext_v : valid b l (next b l j) := nbj.2.1
  have hprev : prev b l (next b l j) = j := nbj.2.2.2.1
  have hcn : xy e.b = xy (edge b l (next b l j)).a := by
    have h := (neighbors hk b (next b l j) hnext_v).2.2.2.2
    rw [hprev] at h; exact h
  have ea := axial hk b j hj
  have hray : ray (xy e.a) (direction e) ((lengthXY e : ℝ) - delta) =
      ray (xy (edge b l (next b l j)).a) (direction e) (-delta) := by
    rw [rayEnd ea.2, hcn]; congr 1; ring
  have hz : (e.b.z : ℝ) = e.a.z := by exact_mod_cast ea.1.symm
  change atZ (ray (xy (edge b l (next b l j)).a) (direction (edge b l (prev b l (next b l j)))) (-delta))
    (edge b l (prev b l (next b l j))).b.z = _
  rw [hprev, ← hray, hz]

private theorem clipped_mem_iff {k : ℤ} (hk : 1 ≤ k) (b : Branch) {j : Tag}
    (hj : valid b (layout k b) j) (q : Space) :
    q ∈ segment ℝ (joinE b (layout k b) j) (joinA b (layout k b) (next b (layout k b) j)) ↔
      ∃ s ∈ Icc delta ((lengthXY (edge b (layout k b) j) : ℝ) - delta),
        q = atZ (ray (xy (edge b (layout k b) j).a) (direction (edge b (layout k b) j)) s)
          (edge b (layout k b) j).a.z := by
  have ea := axial hk b j hj
  have hLe : (1 : ℝ) ≤ lengthXY (edge b (layout k b) j) := by exact_mod_cast (lengthData ea.2).1
  rw [joinA_next_eq hk b hj]
  exact ray_sub_segment (by unfold delta; linarith) q

private theorem clipped_sub_edge {k : ℤ} (hk : 1 ≤ k) (b : Branch) {j : Tag}
    (hj : valid b (layout k b) j) :
    segment ℝ (joinE b (layout k b) j) (joinA b (layout k b) (next b (layout k b) j)) ⊆
      rectangle (edge b (layout k b) j) := by
  intro q hq
  let l := layout k b; let e := edge b l j
  have ea := axial hk b j hj
  have hLe : (1 : ℝ) ≤ lengthXY e := by exact_mod_cast (lengthData ea.2).1
  obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := (clipped_mem_iff hk b hj q).mp hq
  rw [edge_eq_segment hk b hj]
  have hpa : point e.a = atZ (ray (xy e.a) (direction e) 0) e.a.z := by
    apply Prod.ext <;> [simp [point, atZ, ray, xy]; (apply Prod.ext <;> simp [point, atZ, ray, xy])]
  have hpb : point e.b = atZ (ray (xy e.a) (direction e) (lengthXY e)) e.a.z := by
    obtain ⟨_, hx, hy⟩ := lengthData ea.2
    apply Prod.ext
    · dsimp [point, atZ, ray, xy]; exact hx
    · apply Prod.ext
      · dsimp [point, atZ, ray, xy]; exact hy
      · dsimp [point, atZ]; exact_mod_cast ea.1.symm
  rw [hpa, hpb, ray_sub_segment (by linarith)]
  exact ⟨s, ⟨by unfold delta at hs0; linarith, by unfold delta at hs1; linarith⟩, rfl⟩

private theorem clipped_meets_inner {k : ℤ} (hk : 1 ≤ k) (b : Branch) {i : Tag}
    (hi : valid b (layout k b) i) {q : Space}
    (hq : q ∈ carriers (clippedEdges b (layout k b)))
    (hin : proj q ∈ inner (xy (edge b (layout k b) i).a)) :
    q = joinA b (layout k b) i ∨ q = joinE b (layout k b) i := by
  let l := layout k b
  obtain ⟨seg, hseg, hmem⟩ := hq
  simp only [clippedEdges, List.mem_map] at hseg
  rcases hseg with ⟨j, hj, rfl⟩
  have hj' := (mem_allValidTags hk b j).mp hj
  have hrect : q ∈ rectangle (edge b l j) := clipped_sub_edge hk b hj' hmem
  have hsh : proj q ∈ shadow (edge b l j) := ⟨hrect.1, hrect.2.1⟩
  rcases onlyIncident hk b hi hj' (inner_sub _ hin) hsh with hji | hjp
  · subst hji
    right
    obtain ⟨s, ⟨hs0, _⟩, rfl⟩ := (clipped_mem_iff hk b hi q).mp hmem
    change ray (xy (edge b l j).a) (direction (edge b l j)) s ∈ inner (xy (edge b l j).a) at hin
    rw [ray_inner] at hin
    have hseq : s = delta := le_antisymm hin.2 hs0
    rw [hseq]; rfl
  · subst hjp
    left
    have nb := neighbors hk b i hi
    have fa := axial hk b (prev b l i) nb.1
    obtain ⟨s, ⟨_, hs1⟩, rfl⟩ := (clipped_mem_iff hk b nb.1 q).mp hmem
    have hray : ray (xy (edge b l (prev b l i)).a) (direction (edge b l (prev b l i))) s =
        ray (xy (edge b l i).a) (direction (edge b l (prev b l i))) (s - lengthXY (edge b l (prev b l i))) := by
      rw [← nb.2.2.2.2]; exact rayEnd fa.2 s
    change ray (xy (edge b l (prev b l i)).a) (direction (edge b l (prev b l i))) s ∈
      inner (xy (edge b l i).a) at hin
    rw [hray, ray_inner] at hin
    have hseq : s = (lengthXY (edge b l (prev b l i)) : ℝ) - delta := by linarith
    have hja := joinA_next_eq hk b nb.1
    have hnext_prev : next b (layout k b) (prev b (layout k b) i) = i := nb.2.2.1
    rw [hnext_prev] at hja
    rw [hseq, hja]

private theorem chord_proj_inner (b : Branch) (l : Layout) (j : Tag) {q : Space}
    (hq : q ∈ segment ℝ (joinA b l j) (joinE b l j)) :
    proj q ∈ inner (xy (edge b l j).a) := by
  rw [segment_eq_image] at hq
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hq
  have hp : proj ((1 - t) • joinA b l j + t • joinE b l j) =
      lc (xy (edge b l j).a) (direction (edge b l (prev b l j))) (direction (edge b l j))
        (-delta * (1 - t)) (delta * t) := by
    apply Prod.ext <;> dsimp [proj, joinA, joinE, atZ, ray, lc] <;> ring
  rw [hp]
  exact convex_lc_inner _ _ _ (by linarith) ht0 (by linarith)

private theorem diagram_eq_stageSegs_init {k : ℤ} (hk : 1 ≤ k) (b : Branch) :
    let l := layout k b
    carriers (stageSegs b l [] (allValidTags b l)) = diagram b l (finalStage b) := by
  let l := layout k b
  ext q
  simp only [stageSegs, List.map_nil, List.append_nil, carriers, mem_ofPred_eq,
    List.mem_append, List.mem_flatMap]
  constructor
  · rintro ⟨seg, hseg | ⟨j, hj, hsegj⟩, hmem⟩
    · simp only [clippedEdges, List.mem_map] at hseg
      rcases hseg with ⟨j, hj, rfl⟩
      have hj' := (mem_allValidTags hk b j).mp hj
      exact (terminalCarrier hk b q).mpr ⟨j, hj', Or.inl (clipped_sub_edge hk b hj' hmem)⟩
    · have hj' := (mem_allValidTags hk b j).mp hj
      have hp : q ∈ patch b l j 0 '' Icc 0 1 := by
        rw [← carriers_joinSegs]; exact ⟨seg, hsegj, hmem⟩
      rw [terminalPatch hk b j hj'] at hp
      exact hp.1
  · intro hq
    by_cases hout : outside b l (proj q)
    · obtain ⟨j, hj, vis | sp⟩ := (terminalCarrier hk b q).mp hq
      · have ea := axial hk b j hj
        have hLe : (1 : ℝ) ≤ lengthXY (edge b l j) := by exact_mod_cast (lengthData ea.2).1
        have hpa : point (edge b l j).a = atZ (ray (xy (edge b l j).a) (direction (edge b l j)) 0) (edge b l j).a.z := by
          apply Prod.ext <;> [simp [point, atZ, ray, xy]; (apply Prod.ext <;> simp [point, atZ, ray, xy])]
        have hpb : point (edge b l j).b =
            atZ (ray (xy (edge b l j).a) (direction (edge b l j)) (lengthXY (edge b l j))) (edge b l j).a.z := by
          obtain ⟨_, hx, hy⟩ := lengthData ea.2
          apply Prod.ext
          · dsimp [point, atZ, ray, xy]; exact hx
          · apply Prod.ext
            · dsimp [point, atZ, ray, xy]; exact hy
            · dsimp [point, atZ]; exact_mod_cast ea.1.symm
        rw [edge_eq_segment hk b hj, hpa, hpb, ray_sub_segment (by linarith)] at vis
        obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := vis
        have hs_lo : delta ≤ s := by
          by_contra hlt; push Not at hlt
          exact hout j hj ((ray_inner (xy (edge b l j).a) (direction (edge b l j)) s).mpr
            ⟨by unfold delta; linarith, hlt.le⟩)
        have hs_hi : s ≤ (lengthXY (edge b l j) : ℝ) - delta := by
          by_contra hgt; push Not at hgt
          have nbj := neighbors hk b j hj
          have hcn : xy (edge b l j).b = xy (edge b l (next b l j)).a := by
            have h := (neighbors hk b (next b l j) nbj.2.1).2.2.2.2
            rw [nbj.2.2.2.1] at h; exact h
          have hray : ray (xy (edge b l j).a) (direction (edge b l j)) s =
              ray (xy (edge b l (next b l j)).a) (direction (edge b l j)) (s - lengthXY (edge b l j)) := by
            rw [← hcn]; exact rayEnd ea.2 s
          exact hout (next b l j) nbj.2.1 (by
            change ray (xy (edge b l j).a) (direction (edge b l j)) s ∈ _
            rw [hray, ray_inner]; exact ⟨by linarith, by unfold delta; linarith⟩)
        refine ⟨(joinE b l j, joinA b l (next b l j)), Or.inl ?_,
          (clipped_mem_iff hk b hj _).mpr ⟨s, ⟨hs_lo, hs_hi⟩, rfl⟩⟩
        exact List.mem_map.mpr ⟨j, (mem_allValidTags hk b j).mpr hj, rfl⟩
      · exfalso
        have hsh := spacerShadow hk b j hj sp
        exact hout j hj (by rw [hsh]; norm_num [inner, planar, xy, delta, l])
    · unfold outside at hout; push Not at hout
      obtain ⟨j, hj, hin⟩ := hout
      have hp : q ∈ carriers (joinSegs b l j) := by
        rw [carriers_joinSegs, terminalPatch hk b j hj]; exact ⟨hq, hin⟩
      obtain ⟨seg, hseg, hmem⟩ := hp
      exact ⟨seg, Or.inr ⟨j, (mem_allValidTags hk b j).mpr hj, hseg⟩, hmem⟩

private theorem chordDiagram_eq_stageSegs_done {k : ℤ} (hk : 1 ≤ k) (b : Branch)
    {done : List Tag} (hdone : ∀ j, j ∈ done ↔ valid b (layout k b) j) :
    let l := layout k b
    carriers (stageSegs b l done []) = chordDiagram b l := by
  let l := layout k b
  ext q
  simp only [stageSegs, List.flatMap_nil, List.append_nil, carriers, mem_ofPred_eq,
    List.mem_append, List.mem_map, chordDiagram]
  constructor
  · rintro ⟨seg, hseg | ⟨j, hj, rfl⟩, hmem⟩
    · by_cases hout : outside b l (proj q)
      · left
        simp only [clippedEdges, List.mem_map] at hseg
        rcases hseg with ⟨j, hj, rfl⟩
        have hj' := (mem_allValidTags hk b j).mp hj
        exact ⟨(terminalCarrier hk b q).mpr ⟨j, hj', Or.inl (clipped_sub_edge hk b hj' hmem)⟩, hout⟩
      · right
        unfold outside at hout; push Not at hout
        obtain ⟨i, hi, hin⟩ := hout
        rcases clipped_meets_inner hk b hi ⟨seg, hseg, hmem⟩ hin with rfl | rfl
        · exact ⟨i, hi, left_mem_segment ℝ _ _⟩
        · exact ⟨i, hi, right_mem_segment ℝ _ _⟩
    · exact Or.inr ⟨j, (hdone j).mp hj, hmem⟩
  · rintro (⟨hq, hout⟩ | ⟨i, hi, hmem⟩)
    · have hinit : q ∈ carriers (stageSegs b l [] (allValidTags b l)) := by
        rw [diagram_eq_stageSegs_init hk b]; exact hq
      obtain ⟨seg, hseg, hmem⟩ := hinit
      simp only [stageSegs, List.map_nil, List.append_nil, List.mem_append,
        List.mem_flatMap] at hseg
      rcases hseg with hclip | ⟨j, hj, hsegj⟩
      · exact ⟨seg, Or.inl hclip, hmem⟩
      · exfalso
        have hj' := (mem_allValidTags hk b j).mp hj
        have hp : q ∈ patch b l j 0 '' Icc 0 1 := by
          rw [← carriers_joinSegs]; exact ⟨seg, hsegj, hmem⟩
        rw [terminalPatch hk b j hj'] at hp
        exact hout j hj' hp.2
    · exact ⟨(joinA b l i, joinE b l i), Or.inr ⟨i, (hdone i).mpr hi, rfl⟩, hmem⟩

private theorem replaceAll_aux {k : ℤ} (hk : 1 ≤ k) (b : Branch) :
    let l := layout k b
    ∀ (todo done : List Tag),
      (∀ j ∈ todo, valid b l j) →
      (∀ j ∈ done, valid b l j) →
      todo.Nodup →
      (∀ j ∈ todo, j ∉ done) →
      ∃ h : RelMove (carriers (clippedEdges b l))
          (carriers (stageSegs b l done todo))
          (carriers (stageSegs b l (todo.reverse ++ done) [])),
        PolyhedralMap h.H ∧ PolyhedralMap h.H.symm := by
  intro l todo
  induction todo with
  | nil =>
    intro done _ _ _ _
    let idMove : RelMove (carriers (clippedEdges b l))
        (carriers (stageSegs b l done [])) (carriers (stageSegs b l ([] ++ done) [])) :=
      { H := Homeomorph.refl AmbientTriangle.W
        level := fun _ => rfl
        forward := ⟨PL.time, PL.x, PL.y, PL.z⟩
        backward := ⟨PL.time, PL.x, PL.y, PL.z⟩
        start := fun _ => rfl
        fixed := fun _ _ _ => rfl
        finish := by simp }
    exact ⟨idMove, idMove.forward.polyhedral, idMove.backward.polyhedral⟩
  | cons i rest ih =>
    intro done htodo hdone hnd hdisj
    have hi : valid b l i := htodo i List.mem_cons_self
    have hi_notin_rest : i ∉ rest := (List.nodup_cons.mp hnd).1
    have hrest_nd : rest.Nodup := (List.nodup_cons.mp hnd).2
    have hi_notin_done : i ∉ done := hdisj i List.mem_cons_self
    let Lother := stageSegs b l done rest
    have hmeet : ∀ q ∈ carriers Lother, proj q ∈ inner (xy (edge b l i).a) →
        q = joinA b l i ∨ q = joinE b l i := by
      intro q hq hin
      obtain ⟨seg, hseg, hmem⟩ := hq
      simp only [Lother, stageSegs, List.mem_append, List.mem_map, List.mem_flatMap] at hseg
      rcases hseg with (hclip | ⟨j, hj, rfl⟩) | ⟨j, hj, hsegj⟩
      · exact clipped_meets_inner hk b hi ⟨seg, hclip, hmem⟩ hin
      · exfalso
        have hji : i ≠ j := fun h => hi_notin_done (h ▸ hj)
        have hinj := chord_proj_inner b l j hmem
        exact Set.disjoint_left.mp (boxesDisjoint hk b hi (hdone j hj) hji)
          (inner_sub _ hin) (inner_sub _ hinj)
      · exfalso
        have hji : i ≠ j := fun h => hi_notin_rest (h ▸ hj)
        have hrest_v : valid b l j := htodo j (List.mem_cons_of_mem _ hj)
        have hp : q ∈ patch b l j 0 '' Icc 0 1 := by
          rw [← carriers_joinSegs]; exact ⟨seg, hsegj, hmem⟩
        rw [terminalPatch hk b j hrest_v] at hp
        exact Set.disjoint_left.mp (boxesDisjoint hk b hi hrest_v hji)
          (inner_sub _ hin) (inner_sub _ hp.2)
    obtain ⟨h1, _, _⟩ := polygonalChordReplace_aux
      (xy (edge b l i).a)
      (direction (edge b l (prev b l i)))
      (direction (edge b l i))
      ((edge b l (prev b l i)).b.z : ℝ)
      ((edge b l i).a.z : ℝ)
      (noBacktrack hk b i hi)
      Lother hmeet
    have hdom : carriers (stageSegs b l done (i :: rest)) =
        carriers Lother ∪ (segment ℝ (joinA b l i) (joinC b l i) ∪
          segment ℝ (joinC b l i) (joinD b l i) ∪ segment ℝ (joinD b l i) (joinE b l i)) := by
      rw [← patch_zero_eq_segments, ← carriers_joinSegs]
      ext q
      simp only [stageSegs, Lother, carriers, mem_ofPred_eq, mem_union, List.mem_append,
        List.flatMap_cons]
      constructor
      · rintro ⟨seg, (h1 | h2) | h3, hmem⟩
        · exact Or.inl ⟨seg, Or.inl (Or.inl h1), hmem⟩
        · exact Or.inl ⟨seg, Or.inl (Or.inr h2), hmem⟩
        · rcases h3 with h3a | h3b
          · exact Or.inr ⟨seg, h3a, hmem⟩
          · exact Or.inl ⟨seg, Or.inr h3b, hmem⟩
      · rintro (⟨seg, (h1 | h2) | h3, hmem⟩ | ⟨seg, h3, hmem⟩)
        · exact ⟨seg, Or.inl (Or.inl h1), hmem⟩
        · exact ⟨seg, Or.inl (Or.inr h2), hmem⟩
        · exact ⟨seg, Or.inr (Or.inr h3), hmem⟩
        · exact ⟨seg, Or.inr (Or.inl h3), hmem⟩
    have hcod : carriers (stageSegs b l (i :: done) rest) =
        carriers Lother ∪ segment ℝ (joinA b l i) (joinE b l i) := by
      ext q
      simp only [stageSegs, Lother, carriers, mem_ofPred_eq, mem_union, List.mem_append,
        List.map_cons, List.mem_cons]
      constructor
      · rintro ⟨seg, (h1 | (rfl | h2)) | h3, hmem⟩
        · exact Or.inl ⟨seg, Or.inl (Or.inl h1), hmem⟩
        · exact Or.inr hmem
        · exact Or.inl ⟨seg, Or.inl (Or.inr h2), hmem⟩
        · exact Or.inl ⟨seg, Or.inr h3, hmem⟩
      · rintro (⟨seg, (h1 | h2) | h3, hmem⟩ | hmem)
        · exact ⟨seg, Or.inl (Or.inl h1), hmem⟩
        · exact ⟨seg, Or.inl (Or.inr (Or.inr h2)), hmem⟩
        · exact ⟨seg, Or.inr h3, hmem⟩
        · exact ⟨_, Or.inl (Or.inr (Or.inl rfl)), hmem⟩
    have hclip_sub : carriers (clippedEdges b l) ⊆ carriers Lother := by
      rintro q ⟨seg, hs, hm⟩
      exact ⟨seg, List.mem_append_left _ (List.mem_append_left _ hs), hm⟩
    let m1 : RelMove (carriers (clippedEdges b l))
        (carriers (stageSegs b l done (i :: rest)))
        (carriers (stageSegs b l (i :: done) rest)) :=
      { H := h1.H
        level := h1.level
        forward := h1.forward
        backward := h1.backward
        start := h1.start
        fixed := fun t q hq => h1.fixed t q (hclip_sub hq)
        finish := by rw [hdom, hcod]; exact h1.fixedUnion }
    obtain ⟨m2, _, _⟩ := ih (i :: done)
      (fun j hj => htodo j (List.mem_cons_of_mem _ hj))
      (fun j hj => by rcases List.mem_cons.mp hj with rfl | hj'; exact hi; exact hdone j hj')
      hrest_nd
      (fun j hj hmem => by
        rcases List.mem_cons.mp hmem with rfl | hj'
        · exact hi_notin_rest hj
        · exact hdisj j (List.mem_cons_of_mem _ hj) hj')
    have hrev : rest.reverse ++ i :: done = (i :: rest).reverse ++ done := by
      simp [List.reverse_cons, List.append_assoc]
    rw [hrev] at m2
    let m := m1.comp m2
    exact ⟨m, m.forward.polyhedral, m.backward.polyhedral⟩

/-- Global composition of all local polygonal chord replacements: a single polyhedral PL ambient
    isotopy fixing all clipped edge interiors outside the local `δ`-squares carries the terminal
    diagram to the fully chord-replaced polygonal representative `chordDiagram b l`. -/
theorem globalPolygonalChordReplace {k : ℤ} (hk : 1 ≤ k) (b : Branch) :
    let l := layout k b
    ∃ h : RelMove (carriers (clippedEdges b l))
        (diagram b l (finalStage b)) (chordDiagram b l),
      PolyhedralMap h.H ∧ PolyhedralMap h.H.symm := by
  dsimp only
  let l := layout k b
  obtain ⟨h, _, _⟩ := replaceAll_aux hk b (allValidTags b l) []
    (fun j hj => (mem_allValidTags hk b j).mp hj)
    (fun _ hj => by simp at hj)
    (allValidTags_nodup b l)
    (fun _ _ => by simp)
  rw [diagram_eq_stageSegs_init hk b] at h
  have hdone : ∀ j, j ∈ (allValidTags b l).reverse ++ [] ↔ valid b l j := by
    intro j
    rw [List.append_nil, List.mem_reverse]
    exact mem_allValidTags hk b j
  rw [chordDiagram_eq_stageSegs_done hk b hdone] at h
  exact ⟨h, h.forward.polyhedral, h.backward.polyhedral⟩

/-- Manuscript-coordinate version of `globalPolygonalChordReplace`, transported via `manuscriptChart`. -/
theorem manuscriptGlobalChordReplace {k : ℤ} (hk : 1 ≤ k) (b : Branch) :
    let l := layout k b
    let M := manuscriptChart.map
    ∃ h : RelMove (M '' carriers (clippedEdges b l))
        (M '' diagram b l (finalStage b)) (M '' chordDiagram b l),
      PolyhedralMap h.H ∧ PolyhedralMap h.H.symm := by
  obtain ⟨h, _, _⟩ := globalPolygonalChordReplace hk b
  let g := h.transport manuscriptChart
  exact ⟨g, g.forward.polyhedral, g.backward.polyhedral⟩

/-! ### Boundary-relative ambient planar isotopy inside the `δ`-square (Section S3) -/

private def sliceSeam (t α : ℝ) : ℝ :=
  1 - (t / 2) * (1 + |α|) * max 0 (1 - |α|)

private def sliceRate (t α : ℝ) : ℝ :=
  (t / 2) * (1 + |α|) * max 0 (1 - |α|) / (3 - min 1 |α|)

private def sliceFwd (t α β : ℝ) : ℝ :=
  if 1 ≤ β then
    β - (t / 2) * (1 + |α|) * max 0 (2 - |α| - β)
  else
    β - sliceRate t α * max 0 (β + 2 - |α|)

private def sliceInv (t α γ : ℝ) : ℝ :=
  if sliceSeam t α ≤ γ then
    γ + (t / 2) * (1 + |α|) * max 0 (2 - |α| - γ) / (1 + (t / 2) * (1 + |α|))
  else
    γ + sliceRate t α * max 0 (γ + 2 - |α|) / (1 - sliceRate t α)

private theorem sliceDenom_pos (α : ℝ) : 0 < 3 - min 1 |α| := by
  have := min_le_left (1 : ℝ) |α|; linarith

private theorem sliceRate_bounds {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (α : ℝ) :
    0 ≤ sliceRate t α ∧ sliceRate t α ≤ 1 / 4 := by
  unfold sliceRate
  have ht0 := ht.1; have ht1 := ht.2
  have ha0 : 0 ≤ |α| := abs_nonneg α
  have hd : 2 ≤ 3 - min 1 |α| := by have := min_le_left (1 : ℝ) |α|; linarith
  have hnum0 : 0 ≤ (t / 2) * (1 + |α|) * max 0 (1 - |α|) := by positivity
  have hnum1 : (t / 2) * (1 + |α|) * max 0 (1 - |α|) ≤ 1 / 2 := by
    by_cases h1 : |α| ≤ 1
    · rw [max_eq_right (by linarith)]
      have hsq : (1 + |α|) * (1 - |α|) ≤ 1 := by nlinarith [sq_nonneg |α|]
      nlinarith
    · rw [max_eq_left (by linarith)]; norm_num
  refine ⟨div_nonneg hnum0 (by linarith), ?_⟩
  rw [div_le_iff₀ (by linarith)]
  linarith

private theorem sliceSeam_continuous :
    Continuous (fun u : Icc (0 : ℝ) 1 × ℝ × ℝ => sliceSeam u.1.1 u.2.1) := by
  have hft : Continuous (fun u : Icc (0 : ℝ) 1 × ℝ × ℝ => u.1.1) :=
    continuous_subtype_val.comp continuous_fst
  have hfa : Continuous (fun u : Icc (0 : ℝ) 1 × ℝ × ℝ => |u.2.1|) :=
    continuous_abs.comp (continuous_fst.comp continuous_snd)
  have hc0 : Continuous (fun _ : Icc (0 : ℝ) 1 × ℝ × ℝ => (0 : ℝ)) := continuous_const
  have hc1 : Continuous (fun _ : Icc (0 : ℝ) 1 × ℝ × ℝ => (1 : ℝ)) := continuous_const
  have hmax : Continuous (fun u : Icc (0 : ℝ) 1 × ℝ × ℝ => max (0 : ℝ) (1 - |u.2.1|)) :=
    hc0.max (hc1.sub hfa)
  unfold sliceSeam
  exact hc1.sub (((hft.div_const 2).mul (hc1.add hfa)).mul hmax)

private theorem sliceRate_continuous :
    Continuous (fun u : Icc (0 : ℝ) 1 × ℝ × ℝ => sliceRate u.1.1 u.2.1) := by
  have hft : Continuous (fun u : Icc (0 : ℝ) 1 × ℝ × ℝ => u.1.1) :=
    continuous_subtype_val.comp continuous_fst
  have hfa : Continuous (fun u : Icc (0 : ℝ) 1 × ℝ × ℝ => |u.2.1|) :=
    continuous_abs.comp (continuous_fst.comp continuous_snd)
  have hc0 : Continuous (fun _ : Icc (0 : ℝ) 1 × ℝ × ℝ => (0 : ℝ)) := continuous_const
  have hc1 : Continuous (fun _ : Icc (0 : ℝ) 1 × ℝ × ℝ => (1 : ℝ)) := continuous_const
  have hc3 : Continuous (fun _ : Icc (0 : ℝ) 1 × ℝ × ℝ => (3 : ℝ)) := continuous_const
  have hmax : Continuous (fun u : Icc (0 : ℝ) 1 × ℝ × ℝ => max (0 : ℝ) (1 - |u.2.1|)) :=
    hc0.max (hc1.sub hfa)
  have hmin : Continuous (fun u : Icc (0 : ℝ) 1 × ℝ × ℝ => min (1 : ℝ) |u.2.1|) :=
    hc1.min hfa
  unfold sliceRate
  exact (((hft.div_const 2).mul (hc1.add hfa)).mul hmax).div (hc3.sub hmin)
    fun u => (sliceDenom_pos u.2.1).ne'

private theorem sliceFwd_continuous :
    Continuous (fun u : Icc (0 : ℝ) 1 × ℝ × ℝ => sliceFwd u.1.1 u.2.1 u.2.2) := by
  have hft : Continuous (fun u : Icc (0 : ℝ) 1 × ℝ × ℝ => u.1.1) :=
    continuous_subtype_val.comp continuous_fst
  have hfa : Continuous (fun u : Icc (0 : ℝ) 1 × ℝ × ℝ => |u.2.1|) :=
    continuous_abs.comp (continuous_fst.comp continuous_snd)
  have hfb : Continuous (fun u : Icc (0 : ℝ) 1 × ℝ × ℝ => u.2.2) :=
    continuous_snd.comp continuous_snd
  have hc0 : Continuous (fun _ : Icc (0 : ℝ) 1 × ℝ × ℝ => (0 : ℝ)) := continuous_const
  have hc1 : Continuous (fun _ : Icc (0 : ℝ) 1 × ℝ × ℝ => (1 : ℝ)) := continuous_const
  have hc2 : Continuous (fun _ : Icc (0 : ℝ) 1 × ℝ × ℝ => (2 : ℝ)) := continuous_const
  unfold sliceFwd
  refine Continuous.if_le
    (hfb.sub (((hft.div_const 2).mul (hc1.add hfa)).mul
      (hc0.max ((hc2.sub hfa).sub hfb))))
    (hfb.sub (sliceRate_continuous.mul
      (hc0.max ((hfb.add hc2).sub hfa))))
    hc1 hfb ?_
  intro u hu
  rw [← hu]
  by_cases h1 : |u.2.1| ≤ 1
  · have hm : min 1 |u.2.1| = |u.2.1| := min_eq_right h1
    have hpos : 0 < 3 - |u.2.1| := by linarith
    unfold sliceRate
    rw [hm, max_eq_right (by linarith : (0 : ℝ) ≤ 2 - |u.2.1| - 1),
        max_eq_right (by linarith : (0 : ℝ) ≤ 1 - |u.2.1|),
        max_eq_right (by linarith : (0 : ℝ) ≤ 1 + 2 - |u.2.1|)]
    have hcancel : (1 + 2 - |u.2.1|) = 3 - |u.2.1| := by ring
    rw [hcancel]
    field_simp [hpos.ne']
    ring
  · unfold sliceRate
    rw [max_eq_left (by linarith : 2 - |u.2.1| - 1 ≤ 0),
        max_eq_left (by linarith : 1 - |u.2.1| ≤ 0)]
    ring

private theorem sliceInv_continuous :
    Continuous (fun u : Icc (0 : ℝ) 1 × ℝ × ℝ => sliceInv u.1.1 u.2.1 u.2.2) := by
  have hft : Continuous (fun u : Icc (0 : ℝ) 1 × ℝ × ℝ => u.1.1) :=
    continuous_subtype_val.comp continuous_fst
  have hfa : Continuous (fun u : Icc (0 : ℝ) 1 × ℝ × ℝ => |u.2.1|) :=
    continuous_abs.comp (continuous_fst.comp continuous_snd)
  have hfb : Continuous (fun u : Icc (0 : ℝ) 1 × ℝ × ℝ => u.2.2) :=
    continuous_snd.comp continuous_snd
  have hc0 : Continuous (fun _ : Icc (0 : ℝ) 1 × ℝ × ℝ => (0 : ℝ)) := continuous_const
  have hc1 : Continuous (fun _ : Icc (0 : ℝ) 1 × ℝ × ℝ => (1 : ℝ)) := continuous_const
  have hc2 : Continuous (fun _ : Icc (0 : ℝ) 1 × ℝ × ℝ => (2 : ℝ)) := continuous_const
  unfold sliceInv
  refine Continuous.if_le
    (hfb.add ((((hft.div_const 2).mul (hc1.add hfa)).mul
      (hc0.max ((hc2.sub hfa).sub hfb))).div
      (hc1.add ((hft.div_const 2).mul (hc1.add hfa))) fun u => by
        have ht0 : 0 ≤ u.1.1 := u.1.2.1
        have ha0 : 0 ≤ |u.2.1| := abs_nonneg u.2.1
        have : 0 < 1 + u.1.1 / 2 * (1 + |u.2.1|) := by nlinarith
        exact this.ne'))
    (hfb.add ((sliceRate_continuous.mul
      (hc0.max ((hfb.add hc2).sub hfa))).div
      (hc1.sub sliceRate_continuous) fun u => by
        have hr : sliceRate u.1.1 u.2.1 ≤ 1 / 4 := (sliceRate_bounds u.1.2 u.2.1).2
        have : 0 < 1 - sliceRate u.1.1 u.2.1 := by linarith
        exact this.ne'))
    sliceSeam_continuous hfb ?_
  intro u hu
  rw [← hu]
  by_cases h1 : |u.2.1| ≤ 1
  · have hm : min 1 |u.2.1| = |u.2.1| := min_eq_right h1
    have ht0 : 0 ≤ u.1.1 := u.1.2.1
    have ht1 : u.1.1 ≤ 1 := u.1.2.2
    have ha0 : 0 ≤ |u.2.1| := abs_nonneg u.2.1
    have hd1 : 0 < 1 + u.1.1 / 2 * (1 + |u.2.1|) := by nlinarith
    have hd2 : 0 < 3 - |u.2.1| := by linarith
    have hr := (sliceRate_bounds u.1.2 u.2.1).2
    have hsr : 0 < 1 - sliceRate u.1.1 u.2.1 := by linarith
    have hseam_val : sliceSeam u.1.1 u.2.1 = 1 - u.1.1 / 2 * (1 + |u.2.1|) * (1 - |u.2.1|) := by
      unfold sliceSeam; rw [max_eq_right (by linarith : (0 : ℝ) ≤ 1 - |u.2.1|)]
    have hseam_rate : sliceSeam u.1.1 u.2.1 = 1 - sliceRate u.1.1 u.2.1 * (3 - |u.2.1|) := by
      rw [hseam_val]; unfold sliceRate
      rw [hm, max_eq_right (by linarith : (0 : ℝ) ≤ 1 - |u.2.1|)]
      field_simp [hd2.ne']
    have hlhs : sliceSeam u.1.1 u.2.1 + u.1.1 / 2 * (1 + |u.2.1|) *
        max 0 (2 - |u.2.1| - sliceSeam u.1.1 u.2.1) / (1 + u.1.1 / 2 * (1 + |u.2.1|)) = 1 := by
      rw [hseam_val, max_eq_right (by nlinarith :
        (0 : ℝ) ≤ 2 - |u.2.1| - (1 - u.1.1 / 2 * (1 + |u.2.1|) * (1 - |u.2.1|)))]
      field_simp [hd1.ne']; ring
    have hrhs : sliceSeam u.1.1 u.2.1 + sliceRate u.1.1 u.2.1 *
        max 0 (sliceSeam u.1.1 u.2.1 + 2 - |u.2.1|) / (1 - sliceRate u.1.1 u.2.1) = 1 := by
      rw [hseam_rate, max_eq_right (by nlinarith :
        (0 : ℝ) ≤ 1 - sliceRate u.1.1 u.2.1 * (3 - |u.2.1|) + 2 - |u.2.1|)]
      field_simp [hsr.ne']; ring
    exact hlhs.trans hrhs.symm
  · unfold sliceSeam sliceRate
    rw [max_eq_left (by linarith : 1 - |u.2.1| ≤ 0)]
    simp only [mul_zero, sub_zero, zero_div, zero_mul, add_zero]
    rw [max_eq_left (by linarith : 2 - |u.2.1| - 1 ≤ 0)]
    ring

private theorem sliceInv_left {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (α β : ℝ) :
    sliceInv t α (sliceFwd t α β) = β := by
  have ht0 := ht.1; have ht1 := ht.2
  have ha0 : 0 ≤ |α| := abs_nonneg α
  have hrb := sliceRate_bounds ht α
  have hr0 := hrb.1; have hr1 := hrb.2
  have hk0 : 0 ≤ t / 2 * (1 + |α|) := by nlinarith
  have hd1 : 0 < 1 + t / 2 * (1 + |α|) := by linarith
  have hd2 : 0 < 1 - sliceRate t α := by linarith
  by_cases hβ : 1 ≤ β
  · have hfwd : sliceFwd t α β = β - t / 2 * (1 + |α|) * max 0 (2 - |α| - β) := by
      unfold sliceFwd; simp only [hβ, ↓reduceIte]
    have hge : sliceSeam t α ≤ sliceFwd t α β := by
      rw [hfwd]; unfold sliceSeam
      by_cases h2 : β ≤ 2 - |α|
      · have h1 : |α| ≤ 1 := by linarith
        rw [max_eq_right (by linarith : (0 : ℝ) ≤ 2 - |α| - β),
            max_eq_right (by linarith : (0 : ℝ) ≤ 1 - |α|)]
        nlinarith
      · rw [max_eq_left (by linarith : 2 - |α| - β ≤ 0)]
        have hmax0 : 0 ≤ max 0 (1 - |α|) := le_max_left _ _
        nlinarith
    unfold sliceInv
    simp only [hge, ↓reduceIte]
    rw [hfwd]
    by_cases h2 : β ≤ 2 - |α|
    · rw [max_eq_right (by linarith : (0 : ℝ) ≤ 2 - |α| - β)]
      have h3 : 0 ≤ 2 - |α| - (β - t / 2 * (1 + |α|) * (2 - |α| - β)) := by nlinarith
      rw [max_eq_right h3]
      field_simp [hd1.ne']; ring
    · rw [max_eq_left (by linarith : 2 - |α| - β ≤ 0), mul_zero, sub_zero,
          max_eq_left (by linarith : 2 - |α| - β ≤ 0)]
      ring
  · push Not at hβ
    have hfwd : sliceFwd t α β = β - sliceRate t α * max 0 (β + 2 - |α|) := by
      unfold sliceFwd; simp only [not_le.mpr hβ, ↓reduceIte]
    have hlt : sliceFwd t α β < sliceSeam t α := by
      rw [hfwd]
      by_cases h1 : |α| ≤ 1
      · have hm : min 1 |α| = |α| := min_eq_right h1
        have h3 : 0 < 3 - |α| := by linarith
        have hseam_eq : sliceSeam t α = 1 - sliceRate t α * (3 - |α|) := by
          unfold sliceSeam sliceRate
          rw [hm, max_eq_right (by linarith : (0 : ℝ) ≤ 1 - |α|)]
          field_simp [h3.ne']
        rw [hseam_eq]
        by_cases hbot : |α| - 2 ≤ β
        · rw [max_eq_right (by linarith : (0 : ℝ) ≤ β + 2 - |α|)]
          nlinarith
        · rw [max_eq_left (by linarith : β + 2 - |α| ≤ 0)]
          nlinarith
      · have hsr0 : sliceRate t α = 0 := by
          unfold sliceRate; rw [max_eq_left (by linarith : 1 - |α| ≤ 0)]; ring
        have hsm1 : sliceSeam t α = 1 := by
          unfold sliceSeam; rw [max_eq_left (by linarith : 1 - |α| ≤ 0)]; ring
        rw [hsr0, hsm1]; linarith
    unfold sliceInv
    simp only [not_le.mpr hlt, ↓reduceIte]
    rw [hfwd]
    by_cases hbot : |α| - 2 ≤ β
    · rw [max_eq_right (by linarith : (0 : ℝ) ≤ β + 2 - |α|)]
      have h3 : 0 ≤ β - sliceRate t α * (β + 2 - |α|) + 2 - |α| := by nlinarith
      rw [max_eq_right h3]
      field_simp [hd2.ne']; ring
    · rw [max_eq_left (by linarith : β + 2 - |α| ≤ 0), mul_zero, sub_zero,
          max_eq_left (by linarith : β + 2 - |α| ≤ 0)]
      ring

private theorem sliceInv_right {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (α γ : ℝ) :
    sliceFwd t α (sliceInv t α γ) = γ := by
  have ht0 := ht.1; have ht1 := ht.2
  have ha0 : 0 ≤ |α| := abs_nonneg α
  have hrb := sliceRate_bounds ht α
  have hr0 := hrb.1; have hr1 := hrb.2
  have hk0 : 0 ≤ t / 2 * (1 + |α|) := by nlinarith
  have hd1 : 0 < 1 + t / 2 * (1 + |α|) := by linarith
  have hd2 : 0 < 1 - sliceRate t α := by linarith
  by_cases hγ : sliceSeam t α ≤ γ
  · have hinv : sliceInv t α γ =
        γ + t / 2 * (1 + |α|) * max 0 (2 - |α| - γ) / (1 + t / 2 * (1 + |α|)) := by
      unfold sliceInv; simp only [hγ, ↓reduceIte]
    have hge1 : 1 ≤ sliceInv t α γ := by
      rw [hinv]
      by_cases h2 : γ ≤ 2 - |α|
      · have h1 : |α| ≤ 1 := by
          by_contra hgt; push Not at hgt
          have hsm : sliceSeam t α = 1 := by
            unfold sliceSeam; rw [max_eq_left (by linarith : 1 - |α| ≤ 0)]; ring
          linarith
        rw [max_eq_right (by linarith : (0 : ℝ) ≤ 2 - |α| - γ)]
        unfold sliceSeam at hγ
        rw [max_eq_right (by linarith : (0 : ℝ) ≤ 1 - |α|)] at hγ
        rw [← sub_nonneg]
        have heq : γ + t / 2 * (1 + |α|) * (2 - |α| - γ) / (1 + t / 2 * (1 + |α|)) - 1 =
            (γ - (1 - t / 2 * (1 + |α|) * (1 - |α|))) / (1 + t / 2 * (1 + |α|)) := by
          field_simp [hd1.ne']; ring
        rw [heq]
        exact div_nonneg (by linarith) hd1.le
      · rw [max_eq_left (by linarith : 2 - |α| - γ ≤ 0), mul_zero, zero_div, add_zero]
        by_cases h1 : |α| ≤ 1
        · linarith
        · have hsm : sliceSeam t α = 1 := by
            unfold sliceSeam; rw [max_eq_left (by linarith : 1 - |α| ≤ 0)]; ring
          linarith
    unfold sliceFwd
    simp only [hge1, ↓reduceIte]
    rw [hinv]
    by_cases h2 : γ ≤ 2 - |α|
    · rw [max_eq_right (by linarith : (0 : ℝ) ≤ 2 - |α| - γ)]
      have h3 : 0 ≤ 2 - |α| - (γ + t / 2 * (1 + |α|) * (2 - |α| - γ) / (1 + t / 2 * (1 + |α|))) := by
        have heq : 2 - |α| - (γ + t / 2 * (1 + |α|) * (2 - |α| - γ) / (1 + t / 2 * (1 + |α|))) =
            (2 - |α| - γ) / (1 + t / 2 * (1 + |α|)) := by
          field_simp [hd1.ne']; ring
        rw [heq]; exact div_nonneg (by linarith) hd1.le
      rw [max_eq_right h3]
      field_simp [hd1.ne']; ring
    · rw [max_eq_left (by linarith : 2 - |α| - γ ≤ 0), mul_zero, zero_div, add_zero,
          max_eq_left (by linarith : 2 - |α| - γ ≤ 0)]
      ring
  · push Not at hγ
    have hinv : sliceInv t α γ =
        γ + sliceRate t α * max 0 (γ + 2 - |α|) / (1 - sliceRate t α) := by
      unfold sliceInv; simp only [not_le.mpr hγ, ↓reduceIte]
    have hlt1 : sliceInv t α γ < 1 := by
      rw [hinv]
      by_cases h1 : |α| ≤ 1
      · have hm : min 1 |α| = |α| := min_eq_right h1
        have h3 : 0 < 3 - |α| := by linarith
        have hseam_eq : sliceSeam t α = 1 - sliceRate t α * (3 - |α|) := by
          unfold sliceSeam sliceRate
          rw [hm, max_eq_right (by linarith : (0 : ℝ) ≤ 1 - |α|)]
          field_simp [h3.ne']
        rw [hseam_eq] at hγ
        by_cases hbot : |α| - 2 ≤ γ
        · rw [max_eq_right (by linarith : (0 : ℝ) ≤ γ + 2 - |α|)]
          have heq : 1 - (γ + sliceRate t α * (γ + 2 - |α|) / (1 - sliceRate t α)) =
              (1 - sliceRate t α * (3 - |α|) - γ) / (1 - sliceRate t α) := by
            field_simp [hd2.ne']; ring
          have hpos : 0 < 1 - (γ + sliceRate t α * (γ + 2 - |α|) / (1 - sliceRate t α)) := by
            rw [heq]; exact div_pos (by linarith) hd2
          linarith
        · rw [max_eq_left (by linarith : γ + 2 - |α| ≤ 0), mul_zero, zero_div, add_zero]
          linarith
      · have hsr0 : sliceRate t α = 0 := by
          unfold sliceRate; rw [max_eq_left (by linarith : 1 - |α| ≤ 0)]; ring
        have hsm1 : sliceSeam t α = 1 := by
          unfold sliceSeam; rw [max_eq_left (by linarith : 1 - |α| ≤ 0)]; ring
        rw [hsr0, zero_mul, zero_div, add_zero]
        rw [hsm1] at hγ
        exact hγ
    unfold sliceFwd
    simp only [not_le.mpr hlt1, ↓reduceIte]
    rw [hinv]
    by_cases hbot : |α| - 2 ≤ γ
    · rw [max_eq_right (by linarith : (0 : ℝ) ≤ γ + 2 - |α|)]
      have h3 : 0 ≤ γ + sliceRate t α * (γ + 2 - |α|) / (1 - sliceRate t α) + 2 - |α| := by
        have heq : γ + sliceRate t α * (γ + 2 - |α|) / (1 - sliceRate t α) + 2 - |α| =
            (γ + 2 - |α|) / (1 - sliceRate t α) := by
          field_simp [hd2.ne']; ring
        rw [heq]; exact div_nonneg (by linarith) hd2.le
      rw [max_eq_right h3]
      field_simp [hd2.ne']; ring
    · rw [max_eq_left (by linarith : γ + 2 - |α| ≤ 0), mul_zero, zero_div, add_zero,
          max_eq_left (by linarith : γ + 2 - |α| ≤ 0)]
      ring

private theorem sliceFwd_fixed_outside (t α β : ℝ) (hout : 2 ≤ |β - α| ∨ 2 ≤ |β + α|) :
    sliceFwd t α β = β := by
  have hbound : 2 - |α| ≤ β ∨ β ≤ |α| - 2 := by
    rcases hout with h | h <;> rw [le_abs] at h <;> rcases h with h | h <;>
      rcases le_or_gt 0 α with ha | ha
    · rw [abs_of_nonneg ha]; left; linarith
    · rw [abs_of_neg ha]; left; linarith
    · rw [abs_of_nonneg ha]; right; linarith
    · rw [abs_of_neg ha]; right; linarith
    · rw [abs_of_nonneg ha]; left; linarith
    · rw [abs_of_neg ha]; left; linarith
    · rw [abs_of_nonneg ha]; right; linarith
    · rw [abs_of_neg ha]; right; linarith
  unfold sliceFwd sliceRate
  rcases hbound with hhi | hlo
  · split_ifs with h1
    · rw [max_eq_left (by linarith : 2 - |α| - β ≤ 0)]; ring
    · rw [max_eq_left (by linarith : 1 - |α| ≤ 0)]; ring
  · split_ifs with h1
    · have : 0 ≤ |α| := abs_nonneg α
      rw [max_eq_left (by linarith : 2 - |α| - β ≤ 0)]; ring
    · rw [max_eq_left (by linarith : β + 2 - |α| ≤ 0)]; ring

/-- Boundary-relative ambient planar isotopy of the `δ`-square carrying the projected chord
    `A'E'` onto the smooth arc `B(s)`: a continuous family of homeomorphisms of `Plane`
    starting at the identity, fixing every point outside `innerOpen p` (hence fixing the
    entire boundary of `inner p` pointwise), and sending `chordToRounding p a d 0 s` to
    `chordToRounding p a d t s` for all `t, s ∈ [0, 1]`. -/
theorem chordToRoundingAmbient (p : XY) {a d : Dir} (hnb : d ≠ opposite a) :
    ∃ H Hinv : Icc (0 : ℝ) 1 × Plane → Plane,
      Continuous H ∧ Continuous Hinv ∧
      (∀ t q, Hinv (t, H (t, q)) = q) ∧
      (∀ t q, H (t, Hinv (t, q)) = q) ∧
      (∀ q, H (⟨0, by norm_num⟩, q) = q) ∧
      (∀ t q, q ∉ innerOpen p → H (t, q) = q) ∧
      (∀ t s, s ∈ Icc (0 : ℝ) 1 →
        H (t, chordToRounding p a d 0 s) = chordToRounding p a d t.1 s) := by
  by_cases had : a = d
  · subst had
    refine ⟨fun u => u.2, fun u => u.2, continuous_snd, continuous_snd,
      fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl, fun t s _ => ?_⟩
    apply Prod.ext <;> dsimp [chordToRounding, rounding, lc, leftC, rightC] <;> ring
  · let U (q : Plane) : ℝ := -((q.1 - (p.1 : ℝ)) * vx a + (q.2 - (p.2 : ℝ)) * vy a) / delta
    let V (q : Plane) : ℝ := ((q.1 - (p.1 : ℝ)) * vx d + (q.2 - (p.2 : ℝ)) * vy d) / delta
    let toAB (q : Plane) : ℝ × ℝ := (V q - U q, U q + V q)
    let fromAB (α β : ℝ) : Plane := lc p a d (-delta * ((β - α) / 2)) (delta * ((β + α) / 2))
    have hUV_inv : ∀ q : Plane, fromAB (toAB q).1 (toAB q).2 = q := by
      intro q
      cases a <;> cases d <;> (try exact (had rfl).elim) <;> (try exact (hnb rfl).elim) <;>
        (apply Prod.ext <;> dsimp [fromAB, toAB, U, V, lc, vx, vy, delta] <;> ring)
    have hAB_inv : ∀ α β : ℝ, toAB (fromAB α β) = (α, β) := by
      intro α β
      cases a <;> cases d <;> (try exact (had rfl).elim) <;> (try exact (hnb rfl).elim) <;>
        (apply Prod.ext <;> dsimp [fromAB, toAB, U, V, lc, vx, vy, delta] <;> ring)
    have hopen : ∀ q : Plane, q ∈ innerOpen p ↔ |U q| < 1 ∧ |V q| < 1 := by
      have habs_div : ∀ x : ℝ, |x / delta| < 1 ↔ |x| < delta := fun x => by
        have hd : 0 < delta := by norm_num [delta]
        rw [abs_div, abs_of_pos hd, div_lt_one hd]
      intro q
      cases a <;> cases d <;>
        first
        | exact (had rfl).elim
        | exact (hnb rfl).elim
        | (simp only [innerOpen, mem_ofPred_eq, U, V, vx, vy, mul_zero, mul_one, mul_neg,
            add_zero, zero_add, neg_neg, habs_div, abs_neg]; exact and_comm)
        | simp only [innerOpen, mem_ofPred_eq, U, V, vx, vy, mul_zero, mul_one, mul_neg,
            add_zero, zero_add, neg_neg, habs_div, abs_neg]
    let fromABp (z : ℝ × ℝ) : Plane := fromAB z.1 z.2
    have hU_c : Continuous U :=
      ((((continuous_fst.sub continuous_const).mul continuous_const).add
        ((continuous_snd.sub continuous_const).mul continuous_const)).neg).div_const delta
    have hV_c : Continuous V :=
      (((continuous_fst.sub continuous_const).mul continuous_const).add
        ((continuous_snd.sub continuous_const).mul continuous_const)).div_const delta
    have htoAB_c : Continuous toAB := (hV_c.sub hU_c).prodMk (hU_c.add hV_c)
    have hfromAB_c : Continuous fromABp := by
      have h1 : Continuous (fun z : ℝ × ℝ => -delta * ((z.2 - z.1) / 2)) :=
        continuous_const.mul ((continuous_snd.sub continuous_fst).div_const 2)
      have h2 : Continuous (fun z : ℝ × ℝ => delta * ((z.2 + z.1) / 2)) :=
        continuous_const.mul ((continuous_snd.add continuous_fst).div_const 2)
      change Continuous (fun z : ℝ × ℝ =>
        ((p.1 : ℝ) + (-delta * ((z.2 - z.1) / 2)) * vx a + (delta * ((z.2 + z.1) / 2)) * vx d,
         (p.2 : ℝ) + (-delta * ((z.2 - z.1) / 2)) * vy a + (delta * ((z.2 + z.1) / 2)) * vy d))
      exact ((continuous_const.add (h1.mul continuous_const)).add (h2.mul continuous_const)).prodMk
        ((continuous_const.add (h1.mul continuous_const)).add (h2.mul continuous_const))
    let pair (u : Icc (0 : ℝ) 1 × Plane) : Icc (0 : ℝ) 1 × ℝ × ℝ := (u.1, toAB u.2)
    have hpair_c : Continuous pair := continuous_fst.prodMk (htoAB_c.comp continuous_snd)
    let fwdMap : Icc (0 : ℝ) 1 × ℝ × ℝ → ℝ := fun z => sliceFwd z.1.1 z.2.1 z.2.2
    let invMap : Icc (0 : ℝ) 1 × ℝ × ℝ → ℝ := fun z => sliceInv z.1.1 z.2.1 z.2.2
    let stepFwd (u : Icc (0 : ℝ) 1 × Plane) : ℝ × ℝ := ((toAB u.2).1, fwdMap (pair u))
    let stepInv (u : Icc (0 : ℝ) 1 × Plane) : ℝ × ℝ := ((toAB u.2).1, invMap (pair u))
    have hstepFwd_c : Continuous stepFwd :=
      (continuous_fst.comp (htoAB_c.comp continuous_snd)).prodMk (sliceFwd_continuous.comp hpair_c)
    have hstepInv_c : Continuous stepInv :=
      (continuous_fst.comp (htoAB_c.comp continuous_snd)).prodMk (sliceInv_continuous.comp hpair_c)
    let H : Icc (0 : ℝ) 1 × Plane → Plane := fromABp ∘ stepFwd
    let Hinv : Icc (0 : ℝ) 1 × Plane → Plane := fromABp ∘ stepInv
    refine ⟨H, Hinv, hfromAB_c.comp hstepFwd_c, hfromAB_c.comp hstepInv_c, ?_, ?_, ?_, ?_, ?_⟩
    · intro t q
      dsimp only [H, Hinv, Function.comp_apply, fromABp, stepFwd, stepInv, fwdMap, invMap, pair]
      rw [hAB_inv, sliceInv_left t.2, hUV_inv]
    · intro t q
      dsimp only [H, Hinv, Function.comp_apply, fromABp, stepFwd, stepInv, fwdMap, invMap, pair]
      rw [hAB_inv, sliceInv_right t.2, hUV_inv]
    · intro q
      dsimp only [H, Function.comp_apply, fromABp, stepFwd, fwdMap, pair]
      have h0 : sliceFwd 0 (toAB q).1 (toAB q).2 = (toAB q).2 := by
        unfold sliceFwd sliceRate; split_ifs <;> ring
      rw [h0, hUV_inv]
    · intro t q hq
      rw [hopen] at hq
      push Not at hq
      have hout : 2 ≤ |(toAB q).2 - (toAB q).1| ∨ 2 ≤ |(toAB q).2 + (toAB q).1| := by
        dsimp only [toAB]
        by_cases hu : |U q| < 1
        · right
          have hv : 1 ≤ |V q| := hq hu
          have heq : U q + V q + (V q - U q) = 2 * V q := by ring
          rw [heq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith
        · left
          have hu' : 1 ≤ |U q| := not_lt.mp hu
          have heq : U q + V q - (V q - U q) = 2 * U q := by ring
          rw [heq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith
      dsimp only [H, Function.comp_apply, fromABp, stepFwd, fwdMap, pair]
      rw [sliceFwd_fixed_outside t.1 _ _ hout, hUV_inv]
    · intro t s hs
      have hch : chordToRounding p a d 0 s = fromAB (2 * s - 1) 1 := by
        apply Prod.ext <;> dsimp [chordToRounding, fromAB, lc] <;> ring
      dsimp only [H, Function.comp_apply, fromABp, stepFwd, fwdMap, pair]
      rw [hch, hAB_inv]
      have hα1 : |2 * s - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hfwd : sliceFwd t.1 (2 * s - 1) 1 = 1 - 2 * t.1 * s * (1 - s) := by
        unfold sliceFwd
        simp only [le_rfl, ↓reduceIte]
        rw [max_eq_right (by linarith : (0 : ℝ) ≤ 2 - |2 * s - 1| - 1)]
        calc
          1 - t.1 / 2 * (1 + |2 * s - 1|) * (2 - |2 * s - 1| - 1)
              = 1 - t.1 / 2 * (1 - |2 * s - 1| ^ 2) := by ring
          _ = 1 - t.1 / 2 * (1 - (2 * s - 1) ^ 2) := by rw [sq_abs]
          _ = 1 - 2 * t.1 * s * (1 - s) := by ring
      rw [hfwd]
      apply Prod.ext <;> dsimp [chordToRounding, rounding, fromAB, lc, leftC, rightC] <;> ring

end
end PetalProjection

#print axioms PetalProjection.triangleMove
#print axioms PetalProjection.terminal_decomp
#print axioms PetalProjection.polygonalChordReplace
#print axioms PetalProjection.manuscriptChordReplace
#print axioms PetalProjection.globalPolygonalChordReplace
#print axioms PetalProjection.manuscriptGlobalChordReplace
#print axioms PetalProjection.chordToRounding_inj
#print axioms PetalProjection.chordToRounding_inside
#print axioms PetalProjection.chordToRounding_inside_open
#print axioms PetalProjection.chordToRoundingAmbient
