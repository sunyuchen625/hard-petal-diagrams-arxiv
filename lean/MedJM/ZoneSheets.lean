import ZoneFaces

namespace HardPetal.Zone
open AmbientTriangle Set Filter Topology Petal Flat
noncomputable section

variable {G : Type} [Group G] {n i j k : ℕ} {x y z : Plane} {K : Set V} {u v : V → G}

variable {C : Atlas Kᶜ G} {P : Set Plane} {p q : V}

def point (n : ℕ) (x : Plane) (y : ℝ) : V := (x.2+n,y,x.1)
theorem at_point (n : ℕ) (x : Plane) (y : ℝ) :
    proj n (point n x y)=x := by simp [point,proj]
theorem project (n : ℕ) : Continuous (proj n) := by unfold proj;fun_prop

theorem cylinder (n : ℕ) (l : IsPreconnected P) : IsPreconnected (proj n ⁻¹' P) := by
  have g : proj n ⁻¹' P=(fun z : Plane × ℝ => point n z.1 z.2) '' (P ×ˢ univ) := by
    ext a
    constructor
    · intro b
      exact ⟨(proj n a,a.2.1),⟨b,trivial⟩,by simp [proj,point]⟩
    rintro ⟨⟨x,y⟩,⟨b,_⟩,rfl⟩
    exact show proj n (point n x y)∈P by rw [at_point];exact b
  rw [g]
  apply (l.prod isPreconnected_univ).image
  unfold point
  fun_prop

theorem agreement (h : Panel C (Flat.up K) u) (k : Panel C (down K) v)
    (n : ℕ) (s : P ⊆ (proj n '' K)ᶜ) (l : IsPreconnected P)
    (a : proj n p∈P) (b : proj n q∈P) : u p * (v p)⁻¹=u q*(v q)⁻¹ := by
  have g : proj n ⁻¹' P ⊆ Flat.up K ∩ down K := fun _ m => (overlap n).mpr (s m)
  exact (Triv.compare (h.trivial.mono (g.trans inter_subset_left))
    (k.trivial.mono (g.trans inter_subset_right)) (g.trans (inter_subset_left.trans h.inside))).equal
      (cylinder n l) a b

structure Reading (n : ℕ) (K : Set V) (C : Atlas Kᶜ G) (u v : V → G) (A : ℕ → G) : Prop where
  top : Panel C (Flat.up K) u
  bot : Panel C (Flat.down K) v
  zero : ∀ p, proj n p∈outside n → u p*(v p)⁻¹=1
  one : ∀ i<2*n+1, ∀ p, proj n p∈inner n i → u p*(v p)⁻¹=A i

theorem reading (h : 1≤n) (k : IsCompact K) (e : proj n '' K=ink n) (C : Atlas Kᶜ G) :
    ∃ u v A, Reading n K C u v A := by
  obtain ⟨a,l⟩ := panels C k (one_ne_zero : (1:ℝ)≠0)
  obtain ⟨b,m⟩ := panels C k (neg_ne_zero.mpr (one_ne_zero : (1:ℝ)≠0))
  obtain ⟨⟨w,g⟩,d⟩ := connected n
  let r := (a (point n w 0)*(b (point n w 0))⁻¹)⁻¹
  let t := fun x => r*a x
  have y : Panel C (Flat.up K) t := ⟨l.inside,l.openSet,l.connected,Triv.shift l.trivial r⟩
  refine ⟨t,b,fun i => t (point n (sample n i) 0)*(b (point n (sample n i) 0))⁻¹,
    y,m,?_,?_⟩
  · intro p c
    have z : outside n⊆(proj n '' K)ᶜ := fun _ s => by rw [e];exact (blank h).mpr (.inl s)
    rw [agreement y m n z d c (q:=point n w 0) (by rw [at_point];exact g)]
    unfold t r;simp [mul_assoc]
  intro i j p c
  have z : inner n i⊆(proj n '' K)ᶜ := fun _ s => by rw [e];exact (blank h).mpr (.inr ⟨i,j,s⟩)
  exact agreement y m n z (convex_inner ..).isPreconnected c (by rw [at_point];exact sample_in h j)

end
end HardPetal.Zone
