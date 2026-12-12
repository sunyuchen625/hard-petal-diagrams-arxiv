import LinearSeparation
namespace AmbientTriangle
noncomputable section
open Set
def roof (p : V) := max 0 (1-|p.1|)
def gap (p : V) := max |p.2.2| (max (-p.2.1) (p.2.1-roof p))
def triangle : Set V := {p | |p.1|≤1 ∧ p.2.2=0 ∧ 0≤p.2.1 ∧ p.2.1≤1-|p.1|}
def carriers (L : List (V × V)) : Set V := {p | ∃e∈L, p∈segment ℝ e.1 e.2}
theorem roofPL : PL (fun u=>roof u.2) := (PL.c 0).hi ((PL.c 1).sub PL.x.abs)
theorem gapPL : PL (fun u=>gap u.2) := PL.z.abs.hi (PL.y.neg.hi (PL.y.sub roofPL))
theorem gapNonneg (p : V) : 0≤gap p := (abs_nonneg _).trans (le_max_left ..)
theorem roofZero (p : V) (h : p∈triangle → |p.1|=1) (hg : gap p=0) : roof p=0 := by
  by_cases hx : 1≤|p.1|
  · exact max_eq_left (by linarith)
  · have hp : 0<1-|p.1| := by linarith
    have hmax : roof p = 1-|p.1| := max_eq_right hp.le
    have hz : |p.2.2|≤0 := (le_max_left ..).trans_eq hg
    have hneg : -p.2.1≤0 := ((le_max_left ..).trans (le_max_right ..)).trans_eq hg
    have hpos : p.2.1-roof p≤0 := ((le_max_right ..).trans (le_max_right ..)).trans_eq hg
    have h' := h ⟨by linarith,abs_eq_zero.mp (le_antisymm hz (abs_nonneg _)),by linarith,by linarith⟩
    linarith

def between (s : ℝ) (A B : V) : V := (1-s) • A+s • B
theorem edgeBound (A B : V) (clear : ∀p∈segment ℝ A B, p∈triangle → |p.1|=1) :
    ∃C≥0, ∀p∈segment ℝ A B, roof p≤C*gap p := by
  let aff (a b : ℝ) : Aff := ⟨b-a,a⟩
  let w (s : ℝ) : W := (0,between s A B)
  have charts (s : ℝ) : w s = ((⟨0,0⟩:Aff).val s,(aff A.1 B.1).val s,
      (aff A.2.1 B.2.1).val s,(aff A.2.2 B.2.2).val s) := by
    rcases A with ⟨a,b,c⟩; rcases B with ⟨d,e,f⟩
    simp [w,between,aff,Aff.val,Prod.ext_iff,Prod.smul_mk,Prod.mk_add_mk] <;> ring_nf <;> simp
  have cw : Continuous w := by
    simp_rw [funext charts]
    exact (Aff.cont _).prodMk ((Aff.cont _).prodMk ((Aff.cont _).prodMk (Aff.cont _)))
  have pieces {f} (h : PL f) : Pieces (fun s=>f (w s)) := by
    simp_rw [charts]; exact h.onLine ..
  have belongs (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : (w s).2∈segment ℝ A B := by
    rw [segment_eq_image]; exact ⟨s,hs,rfl⟩
  obtain ⟨C,hC,H⟩ := piecesBound (fun s=>roof (w s).2) (fun s=>gap (w s).2)
    (roofPL.cont.comp cw) (gapPL.cont.comp cw) (pieces roofPL) (pieces gapPL)
    (fun _ _=>gapNonneg _) (fun s hs=>roofZero _ (clear _ (belongs s hs)))
  refine ⟨C,hC,?_⟩; intro p hp
  rw [segment_eq_image] at hp; obtain ⟨s,hs,rfl⟩ := hp; exact H _ hs
theorem carrierBound (L : List (V×V)) (clear : ∀p∈carriers L,p∈triangle → |p.1|=1) :
    ∃ C≥0,∀p∈carriers L,roof p≤C*gap p := by
  obtain ⟨C,hC,H⟩ := listBound L (fun c e=>∀p∈segment ℝ e.1 e.2,roof p≤c*gap p)
    (fun h b p hp=>(b p hp).trans (mul_le_mul_of_nonneg_right h (gapNonneg _)))
    (fun e he=>edgeBound e.1 e.2 (fun p hp=>clear p ⟨e,he,hp⟩))
  exact ⟨C,hC,fun p ⟨e,he,hp⟩=>H e he p hp⟩

theorem fixesBound {C : ℝ} (hC : 0≤C) (t : ℝ) (p : V) (bound : roof p≤C*gap p) :
    F (C+2) (C+1) (t,p)=(t,p) := by
  rcases p with ⟨x,y,z⟩
  let f := max 0 (1-|x|)
  let g := tent (C+1) x z
  have hp : 0<C+1 := by linarith
  have ha : 0<C+2 := by linarith
  change f≤C*max |z| (max (-y) (y-f)) at bound
  change (t,x,push (C+2) (height t g) g y,z)=(t,x,y,z)
  suffices hh : push (C+2) (height t g) g y=y by rw [hh]
  unfold push
  apply max_eq_left
  by_contra! h
  have ht := (lt_min_iff.mp h).1
  have ⟨hleft,hright⟩ := lt_min_iff.mp (lt_min_iff.mp h).2
  have hg : 0<g := by
    have hh : height t g≤g := min_le_right ..
    linarith
  have gt : g=1-|x|-(C+1)*|z| := (max_eq_right (by
    change 0<max 0 (1-|x|-(C+1)*|z|) at hg
    exact (lt_max_iff.mp hg).resolve_left (lt_irrefl _ ) |>.le) : _)
  have hznon := mul_nonneg hp.le (abs_nonneg z)
  have fdef : f=1-|x| := max_eq_right (by linarith)
  have gf : g≤f := by linarith
  have zsmall : (C+1)*|z|<f := by linarith
  have lsmall : (C+1)*(-y)<f := by linarith
  have hr : (C+2)*(y-g)<y := by
    have hlt : y-g<(C+2)⁻¹*y := by linarith
    rw [← div_eq_inv_mul,lt_div_iff₀' ha] at hlt; exact hlt
  have rsmall : (C+1)*(y-f)<f := by
    nlinarith only [hr, mul_nonneg ha.le (sub_nonneg.mpr gf)]
  have allsmall : (C+1)*max |z| (max (-y) (y-f)) < f := by
    rcases max_choice |z| (max (-y) (y-f)) with e|e <;> rw [e]
    · exact zsmall
    · rcases max_choice (-y) (y-f) with e|e <;> rw [e] <;> assumption
  have nonneg : 0≤max |z| (max (-y) (y-f)) := (abs_nonneg _).trans (le_max_left ..)
  linarith

/-- A level-preserving, jointly PL ambient homeomorphism, relative to a
finite union of closed straight segments. The parameter ranges over all reals;
restriction to [0,1] is the ambient isotopy. -/
theorem relativeTriangle (L : List (V×V)) (clear : ∀p∈carriers L,p∈triangle → |p.1|=1) :
    ∃ (H : W ≃ₜ W), (∀u,(H u).1=u.1 ∧ (H u).2.1=u.2.1 ∧ (H u).2.2.2=u.2.2.2) ∧
    PL (fun u=>(H u).2.2.1) ∧ PL (fun u=>(H.symm u).2.2.1) ∧
    (∀p,H (0,p)=(0,p)) ∧ (∀t p,p∈carriers L → H (t,p)=(t,p)) ∧
    (∀x, |x|≤1 → H (1,x,0,0)=(1,x,1-|x|,0)) := by
  obtain ⟨C,hC,h⟩ := carrierBound L clear
  refine ⟨ambient (C+2) (C+1) (by linarith),fun _=>⟨rfl,rfl,rfl⟩,
    forwardPL ..,backwardPL ..,(fun p=>starts _ _ p),fun t p hp=>fixesBound hC t p (h _ hp),(fun x hx=>sends _ _ x hx)⟩
end
end AmbientTriangle
