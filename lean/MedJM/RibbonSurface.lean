import SphereGlue
import RibbonCells

/-! Geometric realization of the complete oriented triangle gluing.
A side parameter increases from the first vertex of its ordered pair
to the second. Attaching it to the opposite side reverses that parameter. -/
namespace HardPetal.Surface
open PetalProjection PetalProjection.Ribbon ReturnGrid Set
noncomputable section

def simplex := {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1+p.2 ≤ 1}
abbrev Delta := ↥simplex
abbrev UnitSeg := ↥(Icc (0:ℝ) 1)
abbrev Tiles (m : ℕ) := Σ _ : Dart m × Kind, Delta

instance : CompactSpace Delta := by
  apply isCompact_iff_compactSpace.mp
  apply ((isCompact_Icc (a:=(0:ℝ)) (b:=1)).prod
    (isCompact_Icc (a:=(0:ℝ)) (b:=1))).of_isClosed_subset
  · exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
  · rintro ⟨x,y⟩ ⟨hx,hy,h⟩
    dsimp at hx hy h ⊢
    exact ⟨⟨hx,by linarith⟩,⟨hy,by linarith⟩⟩

variable {m : ℕ}

instance : Finite (Dart m) := Finite.of_injective
  (fun d : Dart m => (d.label,d.firstPass,d.outgoing)) (by
    rintro ⟨i,p,o⟩ ⟨j,q,r⟩
    simp)

instance : Finite Kind := by
  let code : Kind → Fin 10
    | .diskR => 0 | .diskL => 1 | .gap => 2
    | .bandL => 3 | .innerL => 4 | .bandR => 5 | .innerR => 6
    | .capR => 7 | .capL => 8 | .capGap => 9
  apply Finite.of_injective code
  intro a b h
  cases a <;> cases b <;> first | rfl | simp [code] at h

theorem finiteCover : CompactSpace (Tiles m) := inferInstance

def reverse (r : UnitSeg) : UnitSeg := ⟨1-r.1,sub_nonneg.mpr r.2.2,sub_le_self _ r.2.1⟩

def side (r : UnitSeg) : Side → Delta
  | .a => ⟨(r,0),r.2.1,le_rfl,by simpa using r.2.2⟩
  | .b => ⟨(1-r.1,r),sub_nonneg.mpr r.2.2,r.2.1,by simp⟩
  | .c => ⟨(0,1-r.1),le_rfl,sub_nonneg.mpr r.2.2,by simpa using r.2.1⟩

def point (s : Slot m) (r : UnitSeg) : Tiles m := ⟨(s.1,s.2.1),side r s.2.2⟩

def seam (t : Dart m → Dart m) (x y : Tiles m) :=
  ∃ (s : Slot m) (r : UnitSeg), x=point s r ∧ y=point (opposite t s) (reverse r)

abbrev Sheet (t : Dart m → Dart m) := Quot (seam t)

def polyTurn (k : ℕ) (b : Branch) := vertexTurn (polygonPositive k b) (polygonOver k b)
def braidTurn (k : ℕ) (b : Branch) :=
  vertexTurn (fun _ : Fin (2*k+1) => decide (0<signFor b))
    (fun i => tileOver b (laneAfter i.val true))

theorem sameSeam (k : ℕ) (hk : 1≤k) (b : Branch) :
    seam (polyTurn k b) = seam (braidTurn k b) := by
  funext x y
  unfold seam polyTurn braidTurn
  rw [(identified k hk b).2.1]

/-- Unconditional identification of the two abstract surface models,
affine on each labelled triangle including the cap triangles. -/
theorem model (k : ℕ) (hk : 1≤k) (b : Branch) :
    ∃ e : Sheet (polyTurn k b) ≃ₜ Sheet (braidTurn k b),
      ∀ x, e (Quot.mk _ x) = Quot.mk _ x := by
  apply Sphere.descend isQuotientMap_quot_mk isQuotientMap_quot_mk
  intro x y
  rw [Quot.eq,Quot.eq,sameSeam k hk b]

end
end HardPetal.Surface
#print axioms HardPetal.Surface.model
