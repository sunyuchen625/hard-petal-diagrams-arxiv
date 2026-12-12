import AmbientTriangle
import Mathlib.Analysis.Convex.Segment
import Mathlib.Tactic.FieldSimp
namespace AmbientTriangle
noncomputable section
open Set
structure Aff where
  slope : ℝ
  offset : ℝ
def Aff.val (a : Aff) (s : ℝ) := a.slope*s+a.offset
theorem Aff.cont (a : Aff) : Continuous a.val := (continuous_const.mul continuous_id).add continuous_const
def Pieces (f : ℝ → ℝ) : Prop := ∃ L : List Aff, ∀ s, ∃ a∈L, f s=a.val s
theorem Aff.pieces (a : Aff) : Pieces a.val := ⟨[a], fun _ => ⟨a, by simp,rfl⟩⟩
theorem Pieces.add {f g} (hf : Pieces f) (hg : Pieces g) : Pieces (fun s=>f s+g s) := by
  obtain ⟨A,hA⟩ := hf
  obtain ⟨B,hB⟩ := hg
  let sum (a b : Aff) : Aff := ⟨a.slope+b.slope,a.offset+b.offset⟩
  refine ⟨A.flatMap (fun a=> B.map (sum a)),?_⟩
  intro s; obtain ⟨a,ha,ha'⟩ := hA s; obtain ⟨b,hb,hb'⟩ := hB s
  refine ⟨sum a b,List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩,?_⟩
  dsimp only; rw [ha',hb']; dsimp [Aff.val,sum]; ring
theorem Pieces.scale {f} (hf : Pieces f) (c : ℝ) : Pieces (fun s=>c*f s) := by
  obtain ⟨A,hA⟩ := hf
  let M (a : Aff) : Aff := ⟨c*a.slope,c*a.offset⟩
  refine ⟨A.map M,?_⟩; intro s; obtain ⟨a,ha,h⟩ := hA s
  refine ⟨M a,List.mem_map.mpr ⟨a,ha,rfl⟩,?_⟩
  dsimp only; rw [h]; dsimp [M,Aff.val]; ring
theorem Pieces.choice {f g h : ℝ→ℝ} (hf : Pieces f) (hg : Pieces g)
    (hh : ∀s, h s=f s ∨ h s=g s) : Pieces h := by
  obtain ⟨A,hA⟩ := hf
  obtain ⟨B,hB⟩ := hg
  refine ⟨A++B,?_⟩; intro s
  rcases hh s with he|he
  · obtain ⟨a,ha,h⟩ := hA s; exact ⟨a,List.mem_append_left _ ha,he.trans h⟩
  · obtain ⟨b,hb,h⟩ := hB s; exact ⟨b,List.mem_append_right _ hb,he.trans h⟩
theorem piecesConst (c : ℝ) : Pieces (fun _=>c) := ⟨[⟨0,c⟩],fun s=>⟨⟨0,c⟩,by simp,by simp [Aff.val]⟩⟩

/-- Restricting a lattice expression to a straight spacetime line has
finitely many possible affine formulas. -/
theorem PL.onLine {f} (h : PL f) (T X Y Z : Aff) :
    Pieces (fun s=>f (T.val s,X.val s,Y.val s,Z.val s)) := by
  induction h with
  | c c => exact piecesConst c
  | time => exact T.pieces
  | x => exact X.pieces
  | y => exact Y.pieces
  | z => exact Z.pieces
  | add _ _ i j => exact i.add j
  | scale c _ i => exact i.scale c
  | lo _ _ i j => exact i.choice j (fun _=>min_choice ..)
  | hi _ _ i j => exact i.choice j (fun _=>max_choice ..)

/-- Bound finitely many constants simultaneously. -/
theorem listBound {α : Type*} (L : List α) (P : ℝ → α → Prop)
    (mono : ∀{c d a}, c≤d → P c a → P d a)
    (each : ∀ a∈L, ∃ c≥0, P c a) : ∃ C≥0, ∀a∈L,P C a := by
  induction L with
  | nil => exact ⟨0,le_rfl,by simp⟩
  | cons a L ih =>
    obtain ⟨c,hc,hp⟩ := each a (by simp)
    obtain ⟨d,hd,hq⟩ := ih (fun b hb=>each b (List.mem_cons_of_mem _ hb))
    refine ⟨max c d,hc.trans (le_max_left ..),?_⟩
    intro b hb; rcases List.mem_cons.mp hb with rfl|hb
    · exact mono (le_max_left ..) hp
    · exact mono (le_max_right ..) (hq _ hb)

/-- A common zero cancels the only possible pole of a quotient of two
affine functions; elsewhere compactness supplies a positive denominator. -/
theorem affineBound (a b : Aff) (S : Set ℝ) (hc : IsCompact S)
    (nonneg : ∀s∈S,0≤b.val s) (zero : ∀s∈S,b.val s=0 → a.val s=0) :
    ∃ C≥0, ∀s∈S,a.val s≤C*b.val s := by
  by_cases he : S.Nonempty
  · by_cases hz : ∃s∈S,b.val s=0
    · obtain ⟨r,hr,hrb⟩ := hz
      have hra := zero r hr hrb
      by_cases h : b.slope=0
      · have hz' : ∀s,b.val s=0 := by intro s; simpa [Aff.val,h] using hrb
        exact ⟨0,le_rfl,fun s hs=>by rw [zero _ hs (hz' s)]; simp⟩
      · refine ⟨max 0 (a.slope/b.slope),le_max_left ..,?_⟩
        intro s hs
        have ident : a.val s = (a.slope/b.slope)*b.val s := by
          rw [div_mul_eq_mul_div,eq_div_iff h]
          dsimp [Aff.val] at *
          linear_combination b.slope*hra-a.slope*hrb
        rw [ident]
        exact mul_le_mul_of_nonneg_right (le_max_right ..) (nonneg _ hs)
    · obtain ⟨r,hr,hl⟩ := hc.exists_isMinOn he b.cont.continuousOn
      obtain ⟨u,hu,hh⟩ := hc.exists_isMaxOn he a.cont.continuousOn
      have hp : 0<b.val r := lt_of_le_of_ne (nonneg _ hr) (by intro h; exact hz ⟨r,hr,h.symm⟩)
      let C := max 0 (a.val u/b.val r)
      have hC : 0≤C := le_max_left ..
      refine ⟨C,hC,?_⟩
      intro s hs
      have h₁ : a.val u ≤ C*b.val r := (div_le_iff₀ hp).mp (le_max_right ..)
      exact (hh hs).trans (h₁.trans (mul_le_mul_of_nonneg_left (hl hs) hC))
  · exact ⟨0,le_rfl,fun s hs=>False.elim (he ⟨s,hs⟩)⟩

theorem piecesBound (f d : ℝ→ℝ) (cf : Continuous f) (cd : Continuous d)
    (pf : Pieces f) (pd : Pieces d)
    (hn : ∀s∈Icc 0 1,0≤d s) (hz : ∀s∈Icc 0 1,d s=0 → f s=0) :
    ∃ C≥0, ∀s∈Icc 0 1,f s≤C*d s := by
  obtain ⟨A,hA⟩ := pf
  obtain ⟨B,hB⟩ := pd
  let P (C : ℝ) (a b : Aff) := ∀s∈Icc 0 1,f s=a.val s → d s=b.val s → f s≤C*d s
  have mono {a b : Aff} {c e : ℝ} (h : c≤e) (hp : P c a b) : P e a b :=
    fun s hs ha hb => (hp _ hs ha hb).trans (mul_le_mul_of_nonneg_right h (hn _ hs))
  have allpairs (a b : Aff) : ∃ C≥0,P C a b := by
    let S := (Icc (0:ℝ) 1 ∩ {s | f s=a.val s}) ∩ {s | d s=b.val s}
    have hc : IsCompact S := (isCompact_Icc.inter_right (isClosed_eq cf a.cont)).inter_right (isClosed_eq cd b.cont)
    obtain ⟨C,hC,bound⟩ := affineBound a b S hc (fun s hs=>hs.2 ▸ hn s hs.1.1)
      (fun s hs h=>hs.1.2 ▸ hz s hs.1.1 (hs.2.trans h))
    exact ⟨C,hC,fun s hs ha hb=>by rw [ha,hb]; exact bound s ⟨⟨hs,ha⟩,hb⟩⟩
  obtain ⟨C,hC,H⟩ := listBound A (fun c a=>∀ b∈B,P c a b)
    (fun h H b hb=>mono h (H b hb)) (fun a _=>listBound B (fun c b=>P c a b) (fun h H=>mono h H) (fun b _=>allpairs a b))
  refine ⟨C,hC,?_⟩; intro s hs
  obtain ⟨a,ha,ha'⟩ := hA s; obtain ⟨b,hb,hb'⟩ := hB s
  exact H a ha b hb s hs ha' hb'
end
end AmbientTriangle
