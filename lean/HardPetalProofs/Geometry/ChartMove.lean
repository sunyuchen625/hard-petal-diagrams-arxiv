import RelativeTriangle
namespace AmbientTriangle
noncomputable section
open Set
structure PLMap (M : W→W) : Prop where
  t : PL (fun u=>(M u).1)
  x : PL (fun u=>(M u).2.1)
  y : PL (fun u=>(M u).2.2.1)
  z : PL (fun u=>(M u).2.2.2)
theorem PL.pre {M : W→W} (m : PLMap M) {f} (h : PL f) : PL (fun u=>f (M u)) := by
  induction h with
  | c a => exact PL.c a
  | time => exact m.t
  | x => exact m.x
  | y => exact m.y
  | z => exact m.z
  | add _ _ a b => exact a.add b
  | scale c _ a => exact a.scale c
  | lo _ _ a b => exact a.lo b
  | hi _ _ a b => exact a.hi b
theorem PLMap.pre {M N : W→W} (m : PLMap M) (n : PLMap N) : PLMap (fun u=>M (N u)) :=
  ⟨m.t.pre n,m.x.pre n,m.y.pre n,m.z.pre n⟩
def liftSpace (φ : V ≃ₜ V) : W ≃ₜ W := (Homeomorph.refl ℝ).prodCongr φ
structure Chart where
  map : V ≃ₜ V
  forward : PLMap (liftSpace map)
  backward : PLMap (liftSpace map.symm)
def Chart.inverse (ch : Chart) : Chart := ⟨ch.map.symm,ch.backward,ch.forward⟩
def Chart.then (ch d : Chart) : Chart :=
  ⟨ch.map.trans d.map,d.forward.pre ch.forward,ch.backward.pre d.backward⟩
theorem edgeBoundInChart (chart : Chart) (A B : V)
    (clear : ∀p∈segment ℝ A B, chart.map p∈triangle → |(chart.map p).1|=1) :
    ∃C≥0, ∀p∈segment ℝ A B, roof (chart.map p)≤C*gap (chart.map p) := by
  let aff (a b : ℝ) : Aff := ⟨b-a,a⟩
  let w (s : ℝ) : W := ((⟨0,0⟩:Aff).val s,(aff A.1 B.1).val s,
      (aff A.2.1 B.2.1).val s,(aff A.2.2 B.2.2).val s)
  have hw (s : ℝ) : (w s).2=between s A B := by
    rcases A with ⟨a,b,c⟩; rcases B with ⟨d,e,f⟩
    simp [w,between,aff,Aff.val,Prod.ext_iff,Prod.smul_mk,Prod.mk_add_mk]; ring_nf; simp
  have cw : Continuous w := (Aff.cont _).prodMk ((Aff.cont _).prodMk ((Aff.cont _).prodMk (Aff.cont _)))
  have member (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : (w s).2∈segment ℝ A B := by
    rw [segment_eq_image]; exact ⟨s,hs,(hw s).symm⟩
  have rf := roofPL.pre chart.forward
  have gd := gapPL.pre chart.forward
  obtain ⟨C,hC,H⟩ := piecesBound (fun s=>roof (chart.map (w s).2)) (fun s=>gap (chart.map (w s).2))
    (rf.cont.comp cw) (gd.cont.comp cw) (rf.onLine ⟨0,0⟩ _ _ _) (gd.onLine ⟨0,0⟩ _ _ _)
    (fun _ _=>gapNonneg _) (fun s hs=>roofZero _ (clear _ (member s hs)))
  refine ⟨C,hC,?_⟩; intro p hp
  rw [segment_eq_image] at hp; obtain ⟨s,hs,rfl⟩ := hp
  simpa only [hw,between] using H s hs
def baseArc : Set V := {p | |p.1|≤1 ∧ p.2.1=0 ∧ p.2.2=0}
def roofArc : Set V := {p | |p.1|≤1 ∧ p.2.1=1-|p.1| ∧ p.2.2=0}
structure RelMove (R A B : Set V) where
  H : W ≃ₜ W
  level : ∀u,(H u).1=u.1
  forward : PLMap H
  backward : PLMap H.symm
  start : ∀p,H (0,p)=(0,p)
  fixed : ∀t p,p∈R → H (t,p)=(t,p)
  finish : (fun p=>(H (1,p)).2) '' A = B
theorem chartMove (d : Chart) (L : List (V×V)) (clear : ∀p∈carriers L,d.map p∈triangle → |(d.map p).1|=1) :
    Nonempty (RelMove (carriers L) (d.map ⁻¹' baseArc) (d.map ⁻¹' roofArc)) := by
  obtain ⟨C,hC,Hb⟩ := listBound L (fun c e=>∀p∈segment ℝ e.1 e.2,roof (d.map p)≤c*gap (d.map p))
    (fun h b p hp=>(b p hp).trans (mul_le_mul_of_nonneg_right h (gapNonneg _)))
    (fun e he=>edgeBoundInChart d e.1 e.2 (fun p hp=>clear p ⟨e,he,hp⟩))
  let a := C+2
  let K := C+1
  have ha : 0<a := by dsimp [a]; linarith
  let f := ambient a K ha
  let T := liftSpace d.map
  let H := (T.trans f).trans T.symm
  refine ⟨⟨H,fun _=>rfl,
    d.backward.pre ((show PLMap f from ⟨PL.time,PL.x,forwardPL ..,PL.z⟩).pre d.forward),
    d.backward.pre ((show PLMap f.symm from ⟨PL.time,PL.x,backwardPL ..,PL.z⟩).pre d.forward),?_,?_,?_⟩⟩
  · intro p; change T.symm (F a K (0,d.map p))=_
    rw [starts]; exact Prod.ext rfl (d.map.symm_apply_apply p)
  · rintro t p ⟨e,he,hp⟩
    change T.symm (F a K (t,d.map p))=_
    rw [fixesBound hC t _ (Hb e he p hp)]; exact Prod.ext rfl (d.map.symm_apply_apply p)
  · ext p
    constructor
    · rintro ⟨v,hv,rfl⟩
      obtain ⟨hx,hy,hz⟩ := hv
      have eq : d.map v=((d.map v).1,0,0) := Prod.ext rfl (Prod.ext hy hz)
      change d.map (d.map.symm (F a K (1,d.map v)).2)∈roofArc
      rw [d.map.apply_symm_apply,eq,sends a K _ hx]; exact ⟨hx,rfl,rfl⟩
    · rintro ⟨hx,hy,hz⟩
      let x := (d.map p).1
      refine ⟨d.map.symm (x,0,0),?_,?_⟩
      · change d.map (d.map.symm _)∈baseArc; rw [d.map.apply_symm_apply]; exact ⟨hx,rfl,rfl⟩
      · change d.map.symm (F a K (1,d.map (d.map.symm _))).2=p
        rw [d.map.apply_symm_apply,sends a K x hx]
        apply d.map.injective; rw [d.map.apply_symm_apply]
        exact Prod.ext rfl (Prod.ext hy.symm hz.symm)
end
end AmbientTriangle
