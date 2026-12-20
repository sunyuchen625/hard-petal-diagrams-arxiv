import RibbonPolyline

namespace HardPetal.Surface
open AmbientTriangle HardPetal.Atlas Vertical Set
noncomputable section

def active (p : Rule) : Set ℝ :=
  Icc (0:ℝ) 1 ∩ {r | ∀ a∈p.dom, 0≤a.val (arg r)}

theorem closedCell (p : Rule) : IsCompact (active p) := by
  have cont : Continuous arg :=
    continuous_const.prodMk (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  let r : Piece := ⟨p.dom,p.act.x⟩
  exact isCompact_Icc.inter_right (r.closed.preimage cont)

theorem evalBlend (a : LinearForm) (t x y : ℝ) :
    a.val (arg (blend t x y)) = blend t (a.val (arg x)) (a.val (arg y)) := by
  simp only [LinearForm.val,arg,blend]
  ring

theorem mixCell {p : Rule} {x y : ℝ} (hx : x∈active p) (hy : y∈active p)
    {r : ℝ} (lo : 0≤r) (hi : r≤1) : blend r x y∈active p := by
  have nn {a b : ℝ} (u : 0≤a) (v : 0≤b) : 0≤blend r a b :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr hi) u) (mul_nonneg lo v)
  refine ⟨⟨nn hx.1.1 hy.1.1,?_⟩,?_⟩
  · have k := nn (sub_nonneg.mpr hx.1.2) (sub_nonneg.mpr hy.1.2)
    unfold blend at k ⊢
    linarith
  intro a ha
  rw [evalBlend]
  exact nn (hx.2 _ ha) (hy.2 _ ha)

theorem interpolate {x y z : ℝ} (l : x≤z) (h : z≤y) :
    ∃ r : ℝ, 0≤r ∧ r≤1 ∧ z=blend r x y := by
  rcases (l.trans h).eq_or_lt with e|e
  · exact ⟨0,le_rfl,zero_le_one,by simp [blend,le_antisymm l (h.trans e.ge)]⟩
  have a : 0<y-x := sub_pos.mpr e
  refine ⟨(z-x)/(y-x),div_nonneg (sub_nonneg.mpr l) a.le,
    (div_le_iff₀ a).mpr (by linarith),?_⟩
  unfold blend
  field_simp
  ring

def mark (u : W) : Mark := ⟨u.1,u.2.1,u.2.2.1,u.2.2.2⟩
def shown (p : Rule) (r : ℝ) : Mark := mark (p.act.val (arg r))

theorem line (p : Rule) (r x y : ℝ) :
    shown p (blend r x y) = atPos ⟨shown p x,shown p y⟩ r := by
  simp only [shown,mark,Formula.val,atPos,evalBlend]

/-- A singleton intersection gives a degenerate strip, handled by
the very same order theorem. -/
theorem asStrip (p : Rule) :
    ∃ l : List Strip, ∀ a, Trace l a ↔ ∃ r∈active p, shown p r=a := by
  by_cases n : (active p).Nonempty
  · obtain ⟨x,a,hx⟩ := (closedCell p).exists_isLeast n
    obtain ⟨y,b,hy⟩ := (closedCell p).exists_isGreatest n
    refine ⟨[⟨shown p x,shown p y⟩],fun z => ?_⟩
    simp only [Trace,List.mem_singleton,exists_eq_left]
    constructor
    · rintro ⟨r,lo,hi,rfl⟩
      exact ⟨_,mixCell a b lo hi,line _ _ _ _⟩
    · rintro ⟨r,m,rfl⟩
      obtain ⟨s,lo,hi,rfl⟩ := interpolate (hx m) (hy m)
      exact ⟨_,lo,hi,line _ _ _ _⟩
  · exact ⟨[],fun a => by simp [Trace,Set.not_nonempty_iff_eq_empty.mp n]⟩

end
end HardPetal.Surface
