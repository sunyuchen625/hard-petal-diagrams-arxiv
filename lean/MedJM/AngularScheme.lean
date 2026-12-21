import AngularApproach

namespace HardPetal.Angular
open AmbientTriangle Set Filter Topology Petal Flat Zone
noncomputable section

variable {G : Type} [Group G] {n i j k : ℕ} {x y z : Plane} {K : Set V} {u v : V → G} {a : ℕ → G}
variable {w : Word} {p q : V} {b : ℕ}

def paint (n : ℕ) (a : ℕ → G) (i : ℕ) := if i%2=0 then a (slot n (i/2)) else 1

theorem colored (n k : ℕ) (a : ℕ → G) : paint n a (2*k)=a (slot n k) := by simp [paint]
theorem clear (n k : ℕ) (a : ℕ → G) : paint n a (2*k+1)=1 := by
  rw [paint,ite_eq_right (by omega)]

structure Scheme (n : ℕ) (w : Word) (a : ℕ → G) (b : ℕ) (U D : ℕ → G) : Prop where
  cell : ∀ i<L n, (U i)⁻¹ * D i=paint n a i
  up : ∀ i<L n, level w (visit n i)<b → U (prev n i)=U i
  down : ∀ i<L n, ¬level w (visit n i)<b → D (prev n i)=D i

theorem color {C : Atlas Kᶜ G} (r : Reading n K C u v a) (h : 1≤n) (l : i<L n)
    (m : p∈band n b) (g : proj n p∈gap n i) :
    u p*(v p)⁻¹=paint n a i := by
  obtain ⟨k,t,rfl|rfl⟩ := parity l
  · rw [colored];exact r.one _ (inside n k) p (inner_near h t g m.1)
  rw [clear];exact r.zero _ (empty h t g)

theorem Legal.scheme (f : Legal w n) {C : Atlas (curve w)ᶜ G} (r : Reading n (curve w) C u v a)
    (b : ℕ) : ∃ U D, Scheme n w a b U D := by
  obtain ⟨t,d⟩ := convex_frame C (f.free b) (band_nonempty n b) (band_convex n b)
  have g (i : ℕ) : ∃ p, i<L n → p∈band n b ∧ proj n p∈gap n i := by
    by_cases l : i<L n
    · obtain ⟨p,m,k⟩ := gap_point f.depth l b
      exact ⟨p,fun _ => ⟨m,k⟩⟩
    exact ⟨0,fun a => (l a).elim⟩
  choose z k using g
  refine ⟨fun i => t (z i)*(u (z i))⁻¹,fun i => t (z i)*(v (z i))⁻¹,?_,?_,?_⟩
  · intro i l
    rw [←color r f.depth l (k i l).1 (k i l).2]
    simp [mul_assoc]
  · intro i l e
    obtain ⟨p,m,c⟩ := ray_point n b i
    have x := (f.height l m c).1.mpr e
    obtain ⟨s,y⟩ := sides f.depth l c
    have j := precedes l
    exact (f.agree j (k _ j).1 (k _ j).2 m y x inter_subset_left d r.top.trivial).trans
      (f.agree l (k _ l).1 (k _ l).2 m s x inter_subset_left d r.top.trivial).symm
  intro i l e
  obtain ⟨p,m,c⟩ := ray_point n b i
  have x := (f.height l m c).2.mpr e
  obtain ⟨s,y⟩ := sides f.depth l c
  have j := precedes l
  exact (f.agree j (k _ j).1 (k _ j).2 m y x inter_subset_right d r.bot.trivial).trans
    (f.agree l (k _ l).1 (k _ l).2 m s x inter_subset_right d r.bot.trivial).symm

end
end HardPetal.Angular
