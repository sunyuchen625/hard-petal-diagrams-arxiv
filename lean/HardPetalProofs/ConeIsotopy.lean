import ConePieces

/-! Alexander coning and both exterior collars for a boundary-fixed
square homeomorphism in S3. The input charts and the PL sphere itself
are not constructed here. -/
namespace AmbientTriangle.Disk
noncomputable section

structure Half (f g : Point → Point) : Prop where
  maps : ∀ p, box 1 p → box 1 (f p)
  left : ∀ p, box 1 p → g (f p) = p
  bdry : fixes f
  finite : ∀ k, onSquare f k

variable {f g : Point → Point}

theorem cone_left (h : Half f g) (r : ℝ) (p : Point) :
    cone g r (cone f r p) = p := by
  by_cases hp : 0<r ∧ box r p
  · have hq := unscale_box hp.1 hp.2
    have hb := stretch_box hp.1.le (h.maps _ hq)
    have eq : cone f r p = stretch r (f (unscale r p)) := by rw [cone,ite_eq_left hp]
    rw [eq,cone,ite_eq_left ⟨hp.1,hb⟩,(rescale hp.1 _).2,
      h.left _ hq,(rescale hp.1 _).1]
  · have eq : cone f r p = p := by rw [cone,ite_eq_right hp]
    rw [eq,cone,ite_eq_right hp]

def extend (r : ℝ → ℝ → ℝ) (f : Point → Point) (u : W) : W :=
  let q := cone f (r u.1 u.2.2.2) (xy u)
  (u.1,q.1,q.2,u.2.2.2)

theorem extend_left (h : Half f g) (r : ℝ → ℝ → ℝ) :
    Function.LeftInverse (extend r g) (extend r f) := by
  intro u
  have eq := cone_left h (r u.1 u.2.2.2) (xy u)
  exact congrArg (fun p : Point => (u.1,p.1,p.2,u.2.2.2)) eq

def polyMap (e : W → W) : Prop :=
  Polyhedral (fun u => (e u).1) ∧ Polyhedral (fun u => (e u).2.1) ∧
  Polyhedral (fun u => (e u).2.2.1) ∧ Polyhedral (fun u => (e u).2.2.2)

theorem polyMap.cont {e : W → W} (h : polyMap e) : Continuous e :=
  h.1.cont.prodMk (h.2.1.cont.prodMk (h.2.2.1.cont.prodMk h.2.2.2.cont))

theorem extend_poly (h : Half f g) {r : ℝ → ℝ → ℝ}
    (hr : PL (fun u => r u.1 u.2.2.2)) (hn : ∀ t z, 0≤r t z) :
    polyMap (extend r f) :=
  ⟨PL.time.polyhedral,cone_polyhedral (h.finite false) h.bdry hr.polyhedral
    (fun _ => hn _ _),cone_polyhedral (h.finite true) h.bdry hr.polyhedral
    (fun _ => hn _ _),PL.z.polyhedral⟩

def radius (t : ℝ) := min 1 (max 0 (2*t-1))
def depth (t z : ℝ) := min t (max 0 (2-|z|))
def rho (t z : ℝ) := radius (depth t z)

theorem rhoPL : PL (fun u => rho u.1 u.2.2.2) :=
  (PL.c 1).lo ((PL.c 0).hi (((PL.time.lo
    ((PL.c 0).hi ((PL.c 2).sub PL.z.abs))).scale 2).sub (PL.c 1)))

theorem rho0 (t z : ℝ) : 0 ≤ rho t z :=
  le_min zero_le_one (le_max_left _ _)

def ambient (h : Half f g) (i : Half g f) : W ≃ₜ W where
  toFun := extend rho f
  invFun := extend rho g
  left_inv := extend_left h rho
  right_inv := extend_left i rho
  continuous_toFun := (extend_poly h rhoPL rho0).cont
  continuous_invFun := (extend_poly i rhoPL rho0).cont

theorem jointly_PL (h : Half f g) (i : Half g f) :
    polyMap (ambient h i) ∧ polyMap (ambient h i).symm ∧
    ∀ u, ((ambient h i) u).1 = u.1 ∧ ((ambient h i) u).2.2.2 = u.2.2.2 :=
  ⟨extend_poly h rhoPL rho0,extend_poly i rhoPL rho0,fun _ => ⟨rfl,rfl⟩⟩

theorem vanishes (f : Point → Point) (p : Point) : cone f 0 p = p := by
  simp [cone]

theorem rho_zero {t z : ℝ} (h : min t (max 0 (2-|z|)) ≤ 1/2) :
    rho t z = 0 := by
  unfold rho radius depth
  rw [max_eq_left (by linarith),min_eq_right zero_le_one]

theorem starts (f : Point → Point) (u : W) (h : u.1 ≤ 1/2) :
    extend rho f u = u := by
  have hz : rho u.1 u.2.2.2 = 0 := rho_zero ((min_le_left _ _).trans h)
  simp [extend,hz,vanishes,xy]

theorem off (f : Point → Point) (u : W) (h : 2 ≤ |u.2.2.2|) :
    extend rho f u = u := by
  have hz : rho u.1 u.2.2.2 = 0 := by
    apply rho_zero
    exact (min_le_right _ _).trans (max_le (by norm_num) (by linarith))
  simp [extend,hz,vanishes,xy]

theorem fixes_side (h : Half f g) (u : W) (p : 1 ≤ |u.2.1| ∨ 1 ≤ |u.2.2.1|) :
    extend rho f u = u := by
  have h1 : rho u.1 u.2.2.2 ≤ 1 := min_le_left _ _
  have he := outside (r:=rho u.1 u.2.2.2) (p:=xy u) h.bdry
    (p.imp (h1.trans ·) (h1.trans ·))
  unfold extend
  rw [he]
  rfl

theorem core {t z : ℝ} (ht : t ≤ 1) (hz : |z| ≤ 1) : rho t z = radius t := by
  unfold rho depth
  rw [min_eq_left ((show t ≤ 2-|z| by linarith).trans (le_max_right _ _))]

theorem top_ray (f : Point → Point) {p : Point} (hp : box 1 p)
    {a z : ℝ} (h₀ : 0 ≤ a) (h₁ : a ≤ 1) (hz : |z| ≤ 1) :
    cone f (rho ((1+a)/2) z) (stretch a p) = stretch a (f p) := by
  have eq : rho ((1+a)/2) z = a := by
    rw [core (by linarith) hz,radius,show 2*((1+a)/2)-1 = a by ring,
      max_eq_right h₀,min_eq_right h₁]
  rw [eq]
  rcases h₀.eq_or_lt with h|pos
  · subst a; simp [vanishes,stretch]
  · rw [cone,ite_eq_left ⟨pos,stretch_box h₀ hp⟩,(rescale pos _).2]

theorem side_ray (h : Half f g) {p : Point} (hp : rim 1 p)
    {a t z : ℝ} (h₀ : 0 ≤ a) (ht : t ≤ (1+a)/2) :
    cone f (rho t z) (stretch a p) = stretch a p := by
  have le : depth t z ≤ t := min_le_left _ _
  have small : rho t z ≤ a :=
    (min_le_right _ _).trans (max_le h₀ (by linarith))
  apply outside h.bdry
  rcases hp with hx|hy
  · left; simpa [stretch,abs_mul,abs_of_nonneg h₀,hx]
  · right; simpa [stretch,abs_mul,abs_of_nonneg h₀,hy]

theorem ends (f : Point → Point) {p : Point} (hp : box 1 p) {z : ℝ} (hz : |z| ≤ 1) :
    extend rho f (1,p.1,p.2,z) = (1,(f p).1,(f p).2,z) := by
  have eq : cone f (rho 1 z) p = f p := by
    simpa [stretch,show ((1:ℝ)+1)/2 = 1 by norm_num] using
      top_ray f hp zero_le_one le_rfl hz
  simp [extend,xy,eq]

theorem collar {s t z : ℝ} (hz : |z|=1+s) (hs : s ≤ 1) :
    rho t z = radius (min t (1-s)) := by
  rw [rho,depth,hz,show 2-(1+s) = 1-s by ring,max_eq_right (by linarith)]

theorem seam {s t z : ℝ} (hz : |z|=1+s) (hs : s ≤ 1) (he : t+s=1) :
    rho t z = radius t ∧ rho t z = radius (1-s) := by
  rw [collar hz hs,show 1-s=t by linarith,min_self]
  exact ⟨rfl,rfl⟩

end
end AmbientTriangle.Disk
#print axioms AmbientTriangle.Disk.jointly_PL
#print axioms AmbientTriangle.Disk.top_ray
#print axioms AmbientTriangle.Disk.side_ray
#print axioms AmbientTriangle.Disk.seam
