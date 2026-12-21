import PetalReading

namespace HardPetal.Petal
open AmbientTriangle Vertical Warp Set Board
noncomputable section

variable {n i j k : ℕ} {t r : ℝ} {y : Labels}

variable {p q : Word}

def curve (p : Word) :=
  if p.length=1 then plate 0 1 0 else display (p.length/2) (Board.heights p)

theorem poly_curve (p : Word) : Poly (curve p) := by
  unfold curve
  split
  · exact .join (.join (.join (.line ..) (.line ..)) (.line ..)) (.line ..)
  exact Poly.finite (finite_Iio _) fun _ _ => .join (.join (.line ..) (.line ..)) (.line ..)

theorem size (v : IsPetalWord p) (m : p.length≠1) :
    1≤p.length/2 ∧ p.length=2*(p.length/2)+1 := by
  have := v.1
  omega

theorem grid_curve (v : IsPetalWord p) : Iso (diagram p) (curve p) := by
  by_cases m : p.length=1
  · rw [diagram,curve,ite_eq_left m,ite_eq_left m]
    exact reflexive (.join (.join (.join (.line ..) (.line ..)) (.line ..)) (.line ..))
  have ⟨h,k⟩ := size v m
  have s : Row (2*(p.length/2)+1) (Board.heights p) := k ▸ row_height v
  rw [curve,ite_eq_right m,←trace h s]
  exact petal_iso v h k

/-- Data of a single multiple point with nonnested triangular petals.
Each visit is an embedded arc, in cyclic order, whose endpoints
belong to two *different* strands through the multiple point. -/
structure Projection (n : ℕ) (y : Labels) (p : Word) : Prop where
  length : p.length=2*n+1
  trace : curve p=⋃ i∈slots (2*n+1), Set.range (visit n y i)
  arcs : ∀ i<2*n+1, Topology.IsClosedEmbedding (visit n y i)
  turns : ∀ i<2*n+1, visit n y i leave=visit n y ((i+1)%(2*n+1)) enter
  straight : ∀ i<2*n+1, opposite ((fan n).b i) ((fan n).a (i+1)) n ∧
    inArm n y i ∪ outArm n y ((i+1)%(2*n+1)) =
      arc (rod n (slope n (i+1)) (y (i+1)) ((fan n).b i))
        (rod n (slope n (i+1)) (y (i+1)) ((fan n).a (i+1)))
  transverse : ∀ i<2*n+1, ∀ j<2*n+1, i≠j → slope n (i+1)≠slope n (j+1)
  loops : ∀ i<2*n+1, proj n '' Set.range (visit n y i)=outline n i ∧
    0<det (tip n i 0) (tip n i 1)
  separate : ∀ i<2*n+1, ∀ j<2*n+1, i≠j → sector n i ∩ sector n j={(0:Plane)}
  single : ∀ u∈curve p, ∀ v∈curve p, proj n u=proj n v → proj n u≠0 → u=v
  passes : ∀ i<2*n+1, ∀ t, proj n (visit n y i t)=0 ↔ t=enter ∨ t=leave
  center : {u∈curve p | proj n u=0}=Set.range (fun i : Fin (2*n+1) => apex n (y i))
  height : ∀ i (l : i<p.length), (visit n y i enter).2.1=(p[i]:ℝ)
  distinct : Function.Injective (fun i : Fin (2*n+1) => y i)
  word : read n y=p

theorem projection (v : IsPetalWord p) (m : p.length≠1) :
    Projection (p.length/2) (Board.heights p) p := by
  have ⟨h,k⟩ := size v m
  have s : Row (2*(p.length/2)+1) (Board.heights p) := k ▸ row_height v
  have e : curve p=display (p.length/2) (Board.heights p) := ite_eq_right m
  refine ⟨k,by rw [e];simp only [visit_range,display],
    fun _ a => by_height h s a,fun _ a => (next_visit h s a).1,
    fun _ a => ⟨alternates h a,(next_visit h s a).2⟩,
    fun _ a _ b g t => g (distinct_slopes a b t),?_,
    fun _ a _ b g => no_nesting h a b g,?_,fun _ a t => visit_center h a t,
    by rw [e];exact center h s,?_,fun i j d => Fin.ext (s.uniq i.isLt j.isLt d),read_eq k⟩
  · intro i a
    rw [visit_range,image]
    exact ⟨rfl,orientation h a⟩
  · rw [e];exact fun _ a _ b => off_center h _ a b
  intro i a
  rw [(endpoints ..).1];exact height_at a

theorem realization (v : IsPetalWord p) :
    Knot (curve p) ∧ Poly (curve p) ∧ Iso (diagram p) (curve p) ∧
    (∃ L : ℝ, 0<L ∧ ∀ R≥L, CompactSphere.SphereIso R (diagram p) (curve p)) ∧
    ((p=[0] ∧ curve p=plate 0 1 0) ∨ Projection (p.length/2) (Board.heights p) p) := by
  have k := grid_curve v
  refine ⟨k.knot (word_knot v),poly_curve p,k,CompactSphere.transfer (compact_poly
    (poly_diagram _)) k,?_⟩
  by_cases m : p.length=1
  · obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp m
    have w := v.mem_lt (List.mem_singleton.mpr (rfl : x=x))
    rw [m] at w
    rw [show x=0 by omega]
    exact .inl ⟨rfl,rfl⟩
  exact .inr (projection v m)

end
end HardPetal.Petal
