import AngularBuild

namespace HardPetal.Angular
open AmbientTriangle Set Filter Topology Petal Flat Zone
noncomputable section

variable {G : Type} [Group G] {n i j k : ℕ} {x y z : Plane} {K : Set V} {u v : V → G} {a : ℕ → G}
variable {w : Word} {p q : V} {b : ℕ}

def bearing (n : ℕ) (p : V) := (covered n (proj n p)).choose
theorem bounded (n : ℕ) (p : V) : bearing n p<L n := (covered n (proj n p)).choose_spec.1
theorem belongs (n : ℕ) (p : V) : proj n p∈wedge n (bearing n p) :=
  (covered n (proj n p)).choose_spec.2

theorem nearby (n : ℕ) (p : V) : ∀ᶠ q in 𝓝 p, proj n p∈wedge n (bearing n q) := by
  have e : ∀ᶠ q in 𝓝 p, ∀ i∈Iio (L n), proj n q∈wedge n i → proj n p∈wedge n i := by
    rw [eventually_all_finite (finite_Iio _)]
    intro i _
    by_cases g : proj n p∈wedge n i
    · exact Eventually.of_forall fun _ _ => g
    filter_upwards [((closed n i).isOpen_compl.preimage (project n)).eventually_mem
      (show p∈proj n ⁻¹' (wedge n i)ᶜ from g)] with q k l
    exact (k l).elim
  filter_upwards [e] with q g
  exact g _ (bounded n q) (belongs n q)

omit [Group G] in
theorem glued (h : 1≤n) (x : proj n p≠0) {U : ℕ → G}
    (g : ∀ i<L n, proj n p∈beam n i → U (prev n i)=U i) :
    ∀ᶠ q in 𝓝 p, U (bearing n q)=U (bearing n p) := by
  filter_upwards [nearby n p] with q m
  have e (i : ℕ) (l : i<L n) (a : proj n p∈beam n i) (z : V)
      (c : proj n p∈wedge n (bearing n z)) : U (bearing n z)=U i := by
    rcases adjacent h l (bounded n z) a c with rfl|rfl
    · rfl
    rw [←g _ l a,backward (bounded n z)]
  rcases pieces h (bounded n p) x (belongs n p) with a|a|a
  · rw [away h (bounded n p) (bounded n q) a m]
  · exact e _ (bounded n p) a q m
  exact (e _ (follows (bounded n p)) a q m).trans
    (e _ (follows (bounded n p)) a p (belongs n p)).symm

open Classical in
def tag (n : ℕ) (a : ℕ → G) (p : V) :=
  if v : ∃ i<N n, proj n p∈inner n i then a v.choose else 1

theorem one (h : 1≤n) (l : i<N n) (m : proj n p∈inner n i) : tag n a p=a i := by
  have t : ∃ i<N n, proj n p∈inner n i := ⟨i,l,m⟩
  rw [tag,dite_eq_left t]
  exact congrArg a (exclusive h t.choose_spec.1 l t.choose_spec.2 (within h l m))

theorem zero (h : 1≤n) (m : proj n p∈Zone.outside n) : tag n a p=1 := by
  rw [tag,dite_eq_right]
  rintro ⟨i,g,d⟩
  exact m (petals_iff.mpr ⟨i,g,within h g d⟩)

theorem tag_local (f : Legal w n) (a : ℕ → G) (p : V) (u : p∈Flat.up (curve w))
    (d : p∈down (curve w)) : ∀ᶠ q in 𝓝 p, tag n a q=tag n a p := by
  have v := (overlap n).mp ⟨u,d⟩
  rw [f.ink,blank f.depth] at v
  rcases v with e|⟨i,l,k⟩
  · filter_upwards [((Zone.compact n).isClosed.isOpen_compl.preimage (project n)).eventually_mem
      (show p∈proj n ⁻¹' Zone.outside n from e)] with q z
    rw [zero f.depth e,zero f.depth z]
  filter_upwards [((open_inner n i).preimage (project n)).eventually_mem
    (show p∈proj n ⁻¹' inner n i from k)] with q z
  rw [one f.depth l k,one f.depth l z]

end
end HardPetal.Angular
