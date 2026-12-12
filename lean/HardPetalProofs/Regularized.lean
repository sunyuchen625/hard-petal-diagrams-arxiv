import TerminalJoins
import LocalSupport
import CrossingSigns
namespace PetalProjection
open ReturnGrid Set
noncomputable section
def outside (b : Branch) (l : Layout) (q : Plane) := ∀i,valid b l i → q∉inner (xy (edge b l i).a)
def regularized (b : Branch) (l : Layout) (t : ℝ) : Set Space :=
  {q | (q∈diagram b l (finalStage b) ∧ outside b l (proj q)) ∨
      ∃i,valid b l i ∧ q∈patch b l i t '' Icc 0 1}
theorem atZero {k : ℤ} (hk : 1≤k) (b : Branch) :
    let l := layout k b
    regularized b l 0 = diagram b l (finalStage b) := by
  ext q
  constructor
  · rintro (⟨h,_⟩|⟨i,hi,hs⟩)
    · exact h
    · rw [terminalPatch hk b i hi] at hs; exact hs.1
  · intro h; by_cases H : outside b (layout k b) (proj q)
    · exact Or.inl ⟨h,H⟩
    · unfold outside at H; push_neg at H
      obtain ⟨i,hi,hs⟩:=H
      exact Or.inr ⟨i,hi,by rw [terminalPatch hk b i hi]; exact ⟨h,hs⟩⟩
theorem patchContained (b : Branch) (l : Layout) (i : Tag) {t s : ℝ}
    (ht : t∈Icc (0:ℝ) 1) (hs : s∈Icc (0:ℝ) 1) : proj (patch b l i t s)∈inner (xy (edge b l i).a) := by
  let e := edge b l i; let f := edge b l (prev b l i); let p := xy e.a
  change planeOf (localCurve p (direction f) (direction e) f.b.z e.a.z t s)∈inner p
  rcases hs.1.eq_or_lt with h|h; swap
  · rcases hs.2.eq_or_lt with v|v
    · subst s
      rw [(localEnds ..).2]
      change lc p (direction f) (direction e) 0 delta∈inner p
      simpa [lc,ray] using (ray_inner p (direction e) delta).mpr ⟨by norm_num [delta],le_rfl⟩
    · have K:=insideThroughout p (direction f) (direction e) (f.b.z:ℝ) (e.a.z:ℝ) ht ⟨h,v⟩
      exact ⟨K.1.le,K.2.le⟩
  · subst s; rw [(localEnds ..).1]
    change lc p (direction f) (direction e) (-delta) 0∈inner p
    simpa [lc,ray] using (ray_inner p (direction f) (-delta)).mpr ⟨le_rfl,by norm_num [delta]⟩
theorem atBox {k : ℤ} (hk : 1≤k) (b : Branch) (i : Tag) (hi : valid b (layout k b) i)
    {t : ℝ} (ht : t∈Icc (0:ℝ) 1) {q : Space} (hq : proj q∈inner (xy (edge b (layout k b) i).a)) :
    q∈regularized b (layout k b) t ↔ q∈patch b (layout k b) i t '' Icc 0 1 := by
  constructor
  · rintro (⟨_,out⟩|⟨j,hj,s,hs,rfl⟩)
    · exact (out i hi hq).elim
    · by_cases h : i=j
      · subst j; exact ⟨s,hs,rfl⟩
      · exact (Set.disjoint_left.mp (boxesDisjoint hk b hi hj h) (inner_sub _ hq)
            (inner_sub _ (patchContained b _ j ht hs))).elim
  · exact fun h=>Or.inr ⟨i,hi,h⟩
theorem awayFromBoxes (b : Branch) (l : Layout) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) {q : Space}
    (h : outside b l (proj q)) :
    q∈regularized b l t ↔ q∈diagram b l (finalStage b) := by
  constructor
  · rintro (⟨g,_⟩|⟨i,hi,s,hs,rfl⟩)
    · exact g
    · exact (h i hi (patchContained b l i ht hs)).elim
  · exact fun g=>Or.inl ⟨g,h⟩
def doublePoint (K : Set Space) (x : Plane) :=
  ∃q∈K,∃r∈K,proj q=x ∧ proj r=x ∧ q≠r
theorem noBoxDouble {k : ℤ} (hk : 1≤k) (b : Branch) (i : Tag) (hi : valid b (layout k b) i)
    {x : Plane} (hx : x∈inner (xy (edge b (layout k b) i).a)) {t : ℝ} (ht : 0<t) (hu : t≤1) :
    ¬doublePoint (regularized b (layout k b) t) x := by
  rintro ⟨q,hq,r,hr,h₁,h₂,ne⟩
  obtain ⟨s,_,rfl⟩ := (atBox hk b i hi ⟨ht.le,hu⟩ (h₁ ▸ hx)).mp hq
  obtain ⟨v,_,rfl⟩ := (atBox hk b i hi ⟨ht.le,hu⟩ (h₂ ▸ hx)).mp hr
  have H := localProjectedInj (xy (edge b (layout k b) i).a) (noBacktrack hk b i hi)
    ((edge b _ (prev b _ i)).b.z:ℝ) ((edge b _ i).a.z:ℝ) ht hu (h₁.trans h₂.symm)
  exact ne (by rw [H])
end
end PetalProjection
