import LiftClamp

/-! Matching polygonal lifts over a common planar subdivision (S3).
The same ambient map handles all crossings and all closed edges. -/
namespace HardPetal.Vertical
noncomputable section
open AmbientTriangle

def radius (p : Mark) := max (max |p.x| |p.y|) (max |p.z| |p.h|)

theorem radius_bound (p : Mark) (R : ℝ) : radius p≤R ↔ Bounded R p := by
  simp only [radius,Bounded,max_le_iff,and_assoc]

theorem blend_bound {x y r R : ℝ} (a : |x|≤R) (b : |y|≤R) (l : 0≤r) (u : r≤1) :
    |blend r x y| ≤ R := by
  rw [abs_le] at a b ⊢
  unfold blend
  constructor
  · linarith only [mul_le_mul_of_nonneg_left a.1 (sub_nonneg.mpr u),mul_le_mul_of_nonneg_left b.1 l]
  · linarith only [mul_le_mul_of_nonneg_left a.2 (sub_nonneg.mpr u),mul_le_mul_of_nonneg_left b.2 l]

theorem bounded (l : List Strip) : ∃ R : ℝ, 0<R ∧ ∀ p, Trace l p → Bounded R p := by
  obtain ⟨c,hc,h⟩ := listBound l (fun c e => max (radius e.a) (radius e.b)≤c)
    (fun h k => k.trans h) (fun e _ => ⟨max 0 (max (radius e.a) (radius e.b)),le_max_left _ _,
      le_max_right _ _⟩)
  refine ⟨c+1,by linarith,?_⟩
  rintro _ ⟨e,he,r,hr,sr,rfl⟩
  obtain ⟨a,b⟩ := max_le_iff.mp ((h _ he).trans (show c≤c+1 by linarith))
  obtain ⟨x,y,z,w⟩ := (radius_bound _ _).mp a
  obtain ⟨x',y',z',w'⟩ := (radius_bound _ _).mp b
  exact ⟨blend_bound x x' hr sr,blend_bound y y' hr sr,
    blend_bound z z' hr sr,blend_bound w w' hr sr⟩

def lift (dst : Bool) (p : Mark) : V := (p.x,p.y,if dst then p.h else p.z)
def edges (dst : Bool) (l : List Strip) : List (V×V) := l.map fun e => (lift dst e.a,lift dst e.b)

theorem lift_pos (b : Bool) (e : Strip) (r : ℝ) :
    lift b (atPos e r)=(1-r) • lift b e.a + r • lift b e.b := by
  cases b <;> rfl

theorem on_edge (b : Bool) (l : List Strip) (q : V) :
    q∈carriers (edges b l) ↔ ∃ p, Trace l p ∧ lift b p=q := by
  constructor
  · rintro ⟨v,m,k⟩
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp m
    rw [segment_eq_image] at k
    obtain ⟨r,⟨hr,sr⟩,rfl⟩ := k
    exact ⟨_,⟨e,he,r,hr,sr,rfl⟩,lift_pos b e r⟩
  · rintro ⟨p,⟨e,he,r,hr,sr,rfl⟩,rfl⟩
    refine ⟨_,List.mem_map.mpr ⟨e,he,rfl⟩,?_⟩
    rw [segment_eq_image]
    exact ⟨r,⟨hr,sr⟩,(lift_pos b e r).symm⟩

theorem matching_lifts {l : List Strip} (h : Ordered l) :
    ∃ R : ℝ, 0<R ∧ ∃ H : RelMove (exterior R) (carriers (edges false l)) (carriers (edges true l)),
      (∀ p, Trace l p → H.H (1,lift false p)=(1,lift true p)) ∧
      (∀ u, (H.H u).2.1=u.2.1 ∧ (H.H u).2.2.1=u.2.2.1) ∧
      Polyhedral (fun u => (H.H u).2.2.2) ∧ Polyhedral (fun u => (H.H.symm u).2.2.2) := by
  obtain ⟨g,hg⟩ := envelope h
  obtain ⟨R,pos,hR⟩ := bounded l
  let f := compactify R g
  have hit (p : Mark) (hp : Trace l p) : f.homeo (1,lift false p)=(1,lift true p) := by
    have z := agrees (hR p hp) (hg p hp)
    exact congrArg (fun w : ℝ => ((1,p.x,p.y,w) : W)) z
  have support (t : ℝ) (v : V) (hv : t=0 ∨ v∈exterior R) : f.homeo (t,v)=(t,v) :=
    congrArg (fun w : ℝ => ((t,v.1,v.2.1,w) : W)) (fixed R g t v.1 v.2.1 v.2.2 hv)
  have last : (fun p : V => (f.homeo (1,p)).2) '' carriers (edges false l) =
      carriers (edges true l) := by
    ext v
    constructor
    · rintro ⟨u,hu,rfl⟩
      obtain ⟨p,m,rfl⟩ := (on_edge _ _ _).mp hu
      exact (on_edge _ _ _).mpr ⟨p,m,(congrArg Prod.snd (hit p m)).symm⟩
    · intro hv
      obtain ⟨p,m,rfl⟩ := (on_edge _ _ _).mp hv
      exact ⟨_,(on_edge _ _ _).mpr ⟨p,m,rfl⟩,congrArg Prod.snd (hit p m)⟩
  let H : RelMove (exterior R) (carriers (edges false l)) (carriers (edges true l)) :=
    ⟨f.homeo,fun _ => rfl,f.forward,f.backward,
      fun p => support 0 p (.inl rfl),fun t p h => support t p (.inr h),last⟩
  exact ⟨R,pos,H,hit,fun _ => ⟨rfl,rfl⟩,f.fp.polyhedral,f.bp.polyhedral⟩

end
end HardPetal.Vertical

#print axioms HardPetal.Vertical.matching_lifts
