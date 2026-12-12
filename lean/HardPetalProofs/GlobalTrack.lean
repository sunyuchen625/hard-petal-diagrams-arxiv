import Regularized
namespace PetalProjection
open ReturnGrid Set
noncomputable section
abbrev J := Set.Icc (0:ℝ) 1
def fixedPart (b : Branch) (l : Layout) : Set Space :=
  diagram b l (finalStage b) ∩ ⋂ (i : Tag) (_ : valid b l i), (proj ⁻¹' innerOpen (xy (edge b l i).a))ᶜ
def track (b : Branch) (l : Layout) (t : ℝ) (q r : Space) :=
  (q∈fixedPart b l ∧ r=q) ∨ ∃i,valid b l i ∧ ∃s∈Icc (0:ℝ) 1,patch b l i 0 s=q ∧ patch b l i t s=r
private theorem boxEmbedding {k : ℤ} (hk : 1≤k) (b : Branch) (i : Tag) (hi : valid b (layout k b) i)
    {t : ℝ} (ht : t∈Icc (0:ℝ) 1) : Function.Injective (patch b (layout k b) i t) :=
  localEmbedded _ (noBacktrack hk b i hi) _ _ ht
private theorem fixedBoundary (b : Branch) (l : Layout) {i : Tag} (hi : valid b l i) {t u s : ℝ}
    (ht : t∈Icc (0:ℝ) 1) (hs : s∈Icc (0:ℝ) 1) (g : patch b l i t s∈fixedPart b l) :
    patch b l i t s=patch b l i u s := by
  let e:=edge b l i; let f:=edge b l (prev b l i)
  have H := Set.mem_iInter.mp (Set.mem_iInter.mp g.2 i) hi
  change proj (patch b l i t s)∉innerOpen (xy e.a) at H
  rcases hs.1.eq_or_lt with h|h
  · subst s; exact (localEnds ..).1.trans (localEnds ..).1.symm
  · rcases hs.2.eq_or_lt with v|v
    · subst s; exact (localEnds ..).2.trans (localEnds ..).2.symm
    · exact (H (insideThroughout _ (direction f) (direction e) _ _ ht ⟨h,v⟩)).elim
private theorem matchPatch {k : ℤ} (hk : 1≤k) (b : Branch) {i j : Tag}
    (hi : valid b (layout k b) i) (hj : valid b (layout k b) j) {t s v : ℝ}
    (ht : t∈Icc (0:ℝ) 1) (hs : s∈Icc (0:ℝ) 1) (hv : v∈Icc (0:ℝ) 1)
    (H : patch b (layout k b) i t s=patch b (layout k b) j t v) : i=j ∧ s=v := by
  by_cases e : i=j
  · subst j; exact ⟨rfl,boxEmbedding hk b i hi ht H⟩
  · have P:=inner_sub _ (patchContained b (layout k b) i ht hs)
    rw [H] at P
    exact (Set.disjoint_left.mp (boxesDisjoint hk b hi hj e) P (inner_sub _ (patchContained b _ j ht hv))).elim
theorem trackFunctional {k : ℤ} (hk : 1≤k) (b : Branch) {t : ℝ} {q r w : Space}
    (h : track b (layout k b) t q r) (g : track b (layout k b) t q w) : r=w := by
  rcases h with ⟨h,rfl⟩|⟨i,hi,s,hs,rfl,rfl⟩
  · rcases g with ⟨_,rfl⟩|⟨i,hi,s,hs,rfl,rfl⟩
    · rfl
    · exact fixedBoundary b _ hi (by norm_num [mem_Icc]) hs h
  · rcases g with ⟨g,rfl⟩|⟨j,hj,v,hv,H,rfl⟩
    · exact (fixedBoundary b _ hi (by norm_num [mem_Icc]) hs g).symm
    · obtain ⟨rfl,rfl⟩:=matchPatch hk b hj hi (by norm_num [mem_Icc]) hv hs H
      rfl
theorem trackInjective {k : ℤ} (hk : 1≤k) (b : Branch) {t : ℝ} (ht : t∈Icc (0:ℝ) 1)
    {q r w : Space} (h : track b (layout k b) t q w) (g : track b (layout k b) t r w) : q=r := by
  rcases h with ⟨h,rfl⟩|⟨i,hi,s,hs,rfl,rfl⟩
  · rcases g with ⟨_,rfl⟩|⟨i,hi,s,hs,rfl,H⟩
    · rfl
    · rw [←H] at h ⊢; exact fixedBoundary b _ hi ht hs h
  · rcases g with ⟨g,H⟩|⟨j,hj,v,hv,rfl,H⟩
    · subst r; exact (fixedBoundary b _ hi ht hs g).symm
    · obtain ⟨rfl,rfl⟩:=matchPatch hk b hj hi ht hv hs H
      rfl
theorem trackTotal {k : ℤ} (hk : 1≤k) (b : Branch) {q : Space}
    (hq : q∈diagram b (layout k b) (finalStage b)) (t : ℝ) : ∃r,track b (layout k b) t q r := by
  rw [←atZero hk b] at hq
  rcases hq with ⟨g,h⟩|⟨i,hi,s,hs,rfl⟩
  · refine ⟨q,Or.inl ⟨⟨g,?_⟩,rfl⟩⟩
    simp only [mem_iInter,mem_compl_iff,mem_preimage]
    exact fun i hi v=>h i hi ⟨v.1.le,v.2.le⟩
  · exact ⟨_,Or.inr ⟨i,hi,s,hs,rfl,rfl⟩⟩
end
end PetalProjection
