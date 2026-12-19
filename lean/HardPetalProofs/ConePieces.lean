import Polyhedral

/-! Finite closed polyhedral covers for the disk cone in Section S3.
The input is a map specified on the closed square. No formula for its
values away from the square is required. -/
namespace AmbientTriangle
noncomputable section

theorem LinearForm.cont (a : LinearForm) : Continuous a.val := by
  unfold val
  exact (((continuous_const.add (continuous_const.mul PL.time.cont)).add
    (continuous_const.mul PL.x.cont)).add (continuous_const.mul PL.y.cont)).add
      (continuous_const.mul PL.z.cont)

theorem Piece.closed (p : Piece) : IsClosed {u | p.contains u} := by
  have eq : {u | p.contains u} = ⋂ a ∈ {b | b ∈ p.halfspaces}, {u | 0 ≤ a.val u} := by
    ext; simp [contains]
  rw [eq]
  exact isClosed_iInter fun a => isClosed_iInter fun _ =>
    isClosed_le continuous_const a.cont

theorem Polyhedral.cont {f : W → ℝ} (h : Polyhedral f) : Continuous f := by
  obtain ⟨L,cover,valid⟩ := h
  apply continuous_iff_isClosed.mpr
  intro S hS
  have eq : f ⁻¹' S =
      ⋃ c ∈ {c | c ∈ L}, {p | c.contains p} ∩ (c.affine.val ⁻¹' S) := by
    ext u
    simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_ofPred_eq,Set.mem_inter_iff]
    constructor
    · intro h
      obtain ⟨c,hc,hu⟩ := cover u
      exact ⟨c,hc,hu,by rwa [← valid c hc u hu]⟩
    · rintro ⟨c,hc,hu,h⟩
      rwa [valid c hc u hu]
  rw [eq]
  exact L.finite_toSet.isClosed_biUnion fun c _ =>
    c.closed.inter (hS.preimage c.affine.cont)

namespace Disk

abbrev Point := ℝ × ℝ

def xy (u : W) : Point := (u.2.1,u.2.2.1)
def atXY (p : Point) : W := (0,p.1,p.2,0)
def box (r : ℝ) (p : Point) : Prop := |p.1| ≤ r ∧ |p.2| ≤ r
def rim (r : ℝ) (p : Point) : Prop := |p.1| = r ∨ |p.2| = r
def stretch (r : ℝ) (p : Point) : Point := (r*p.1,r*p.2)
def unscale (r : ℝ) (p : Point) : Point := (p.1/r,p.2/r)
def coord (k : Bool) (p : Point) := if k then p.2 else p.1
def axis (k : Bool) : LinearForm := if k then ⟨0,0,0,1,0⟩ else ⟨0,0,1,0,0⟩
theorem axis_val (k : Bool) (p : W) : (axis k).val p = coord k (xy p) := by
  cases k <;> simp [axis,LinearForm.val,coord,xy]

def onSquare (f : Point → Point) (k : Bool) : Prop :=
  ∃ L : List Piece, ∀ p, box 1 p →
    (∃ c ∈ L, c.contains (atXY p)) ∧
    ∀ c ∈ L, c.contains (atXY p) → coord k (f p)=c.affine.val (atXY p)

def fixes (f : Point → Point) := ∀ p, box 1 p → rim 1 p → f p=p

theorem rescale {r : ℝ} (hr : 0<r) (p : Point) :
    stretch r (unscale r p)=p ∧ unscale r (stretch r p)=p := by
  simp [stretch,unscale,mul_div_cancel₀ _ hr.ne',mul_div_cancel_left₀ _ hr.ne']

theorem unscale_box {r : ℝ} (hr : 0<r) {p : Point} (h : box r p) :
    box 1 (unscale r p) := by
  simpa [box,unscale,abs_div,abs_of_pos hr,div_le_iff₀ hr] using h

theorem unscale_rim {r : ℝ} (hr : 0<r) {p : Point} (h : rim r p) :
    rim 1 (unscale r p) := by
  unfold rim at h ⊢
  simp only [unscale,abs_div,abs_of_pos hr,div_eq_iff hr.ne',one_mul]
  exact h

theorem stretch_box {r : ℝ} (hr : 0≤r) {p : Point} (h : box 1 p) :
    box r (stretch r p) := by
  simp only [box,stretch,abs_mul,abs_of_nonneg hr]
  exact ⟨mul_le_of_le_one_right hr h.1,mul_le_of_le_one_right hr h.2⟩

open Classical in
def cone (f : Point → Point) (r : ℝ) (p : Point) : Point :=
  if 0<r ∧ box r p then stretch r (f (unscale r p)) else p

theorem outside {f : Point → Point} (fix : fixes f) {r : ℝ} {p : Point}
    (out : r ≤ |p.1| ∨ r ≤ |p.2|) : cone f r p = p := by
  unfold cone; split
  · rename_i h
    have edge : rim r p := by
      rcases out with g|g
      · exact .inl (le_antisymm h.2.1 g)
      · exact .inr (le_antisymm h.2.2 g)
    rw [fix _ (unscale_box h.1 h.2) (unscale_rim h.1 edge),(rescale h.1 _).1]
  · rfl

def liftForm (l a : LinearForm) :=
  (l.scale a.c).add ⟨0,0,a.x,a.y,0⟩

theorem lift_eval (l a : LinearForm) (p : W) (hr : 0 < l.val p) :
    (liftForm l a).val p = l.val p * a.val (atXY (unscale (l.val p) (xy p))) := by
  rw [liftForm,LinearForm.addVal,LinearForm.scaleVal]
  generalize h : l.val p = r at *
  simp only [LinearForm.val,atXY,unscale,xy,mul_zero,zero_mul,zero_add,add_zero]
  rw [mul_add,mul_add,← mul_assoc, mul_comm r a.x,mul_assoc a.x,
      mul_div_cancel₀ _ hr.ne',← mul_assoc,mul_comm r a.y,mul_assoc a.y,
      mul_div_cancel₀ _ hr.ne',mul_comm r,add_assoc]

def facets (l : LinearForm) : List LinearForm :=
  [l.add (axis false),l.add ((axis false).scale (-1)),
   l.add (axis true),l.add ((axis true).scale (-1))]

theorem facets_box (l : LinearForm) (u : W) :
    (∀ a ∈ facets l, 0≤a.val u) ↔ box (l.val u) (xy u) := by
  simp only [facets,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    LinearForm.addVal,LinearForm.scaleVal,axis_val,coord,Bool.false_eq_true,
    ↓reduceIte,box,abs_le]
  grind

theorem facets_out (l : LinearForm) (u : W) :
    (∃ a ∈ facets l, a.val u ≤ 0) ↔ l.val u ≤ |(xy u).1| ∨ l.val u ≤ |(xy u).2| := by
  simp [facets,or_and_right,exists_or,LinearForm.addVal,LinearForm.scaleVal,
    axis_val,coord,abs_eq_max_neg,le_max_iff]
  grind

def exterior (k : Bool) (c : Piece) (a : LinearForm) : Piece :=
  ⟨a.scale (-1)::c.halfspaces,axis k⟩

def interior (c d : Piece) : Piece :=
  ⟨c.halfspaces++facets c.affine++d.halfspaces.map (liftForm c.affine),
   liftForm c.affine d.affine⟩

def conePieces (k : Bool) (L : List Piece) (c : Piece) : List Piece :=
  (facets c.affine).map (exterior k c) ++ L.map (interior c)

theorem exterior_iff (k : Bool) (c : Piece) (a : LinearForm) (u : W) :
    (exterior k c a).contains u ↔ a.val u ≤ 0 ∧ c.contains u := by
  simp [Piece.contains,exterior,LinearForm.scaleVal]

theorem interior_iff (c d : Piece) (u : W) :
    (interior c d).contains u ↔ (c.contains u ∧ box (c.affine.val u) (xy u)) ∧
      ∀ a ∈ d.halfspaces, 0 ≤ (liftForm c.affine a).val u := by
  simp only [Piece.contains,interior,List.forall_mem_append,List.forall_mem_map,facets_box]

theorem origin_zero (l a : LinearForm) (u : W) (h : l.val u = 0)
    (hb : box (l.val u) (xy u)) : (liftForm l a).val u = 0 ∧ xy u = (0,0) := by
  rw [h] at hb
  obtain ⟨x,y⟩ := hb
  have hx := abs_nonpos_iff.mp x
  have hy := abs_nonpos_iff.mp y
  refine ⟨?_,Prod.ext hx hy⟩
  rw [liftForm,LinearForm.addVal,LinearForm.scaleVal,h]
  simp [xy] at hx hy
  simp [LinearForm.val,hx,hy]

theorem cover (k : Bool) {f : Point → Point} (L : List Piece)
    (valid : ∀ p, box 1 p →
      (∃ c ∈ L, c.contains (atXY p)) ∧
      ∀ c ∈ L, c.contains (atXY p) → coord k (f p)=c.affine.val (atXY p))
    (c : Piece) (u : W) (hu : c.contains u) :
    ∃ a ∈ conePieces k L c, a.contains u := by
  by_cases outer : c.affine.val u ≤ |(xy u).1| ∨ c.affine.val u ≤ |(xy u).2|
  · obtain ⟨a,ha,he⟩ := (facets_out _ _).mpr outer
    exact ⟨_,List.mem_append.mpr (.inl (List.mem_map.mpr ⟨a,ha,rfl⟩)),
      (exterior_iff _ _ _ _).mpr ⟨he,hu⟩⟩
  push Not at outer
  have hp : 0 < c.affine.val u := lt_of_le_of_lt (abs_nonneg _) outer.1
  have hb : box (c.affine.val u) (xy u) := ⟨outer.1.le,outer.2.le⟩
  obtain ⟨d,hd,hp'⟩ := (valid _ (unscale_box hp hb)).1
  refine ⟨_,List.mem_append.mpr (.inr (List.mem_map.mpr ⟨d,hd,rfl⟩)),
    (interior_iff _ _ _).mpr ⟨⟨hu,hb⟩,?_⟩⟩
  intro a ha
  rw [lift_eval _ _ _ hp]
  exact mul_nonneg hp.le (hp' _ ha)

theorem cone_polyhedral {f : Point → Point} {k : Bool} (hf : onSquare f k)
    (fix : fixes f) {r : W → ℝ} (hr : Polyhedral r) (hn : ∀ u, 0 ≤ r u) :
    Polyhedral (fun u => coord k (cone f (r u) (xy u))) := by
  obtain ⟨L,hL⟩ := hf
  obtain ⟨R,hR,val⟩ := hr
  refine ⟨R.flatMap (conePieces k L),?_,?_⟩
  · intro u
    obtain ⟨c,hc,hu⟩ := hR u
    obtain ⟨a,ha,ha'⟩ := cover k L hL c u hu
    exact ⟨a,List.mem_flatMap.mpr ⟨c,hc,ha⟩,ha'⟩
  intro a ha u hu
  change coord k (cone f (r u) (xy u)) = a.affine.val u
  obtain ⟨c,hc,h⟩ := List.mem_flatMap.mp ha
  rcases List.mem_append.mp h with ext|int
  · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ext
    obtain ⟨hb',hu'⟩ := (exterior_iff k c b u).mp hu
    have ho := (facets_out c.affine u).mp ⟨b,hb,hb'⟩
    rw [val _ hc _ hu',outside fix ho,exterior,axis_val]
  · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp int
    obtain ⟨⟨hu',hb⟩,hg⟩ := (interior_iff c d u).mp hu
    have nonneg := hn u
    rw [val _ hc _ hu'] at nonneg ⊢
    change coord k (cone f (c.affine.val u) (xy u)) = (liftForm c.affine d.affine).val u
    rcases nonneg.eq_or_lt with z|pos
    · obtain ⟨hz,h0⟩ := origin_zero _ d.affine _ z.symm hb
      rw [hz,h0,←z]
      cases k <;> simp [cone,coord]
    · have mem : d.contains (atXY (unscale (c.affine.val u) (xy u))) := by
        intro b h
        have hv := hg _ h
        rwa [lift_eval _ _ _ pos,mul_nonneg_iff_of_pos_left pos] at hv
      have eq := (hL _ (unscale_box pos hb)).2 d hd mem
      rw [lift_eval _ _ _ pos,←eq,cone,ite_eq_left ⟨pos,hb⟩]
      cases k <;> rfl

end Disk
end
end AmbientTriangle

#print axioms AmbientTriangle.Polyhedral.cont
#print axioms AmbientTriangle.Disk.cone_polyhedral

