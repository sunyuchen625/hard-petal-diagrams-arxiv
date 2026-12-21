import BoardCorridor

namespace HardPetal.Board
open AmbientTriangle Vertical Warp Set
noncomputable section

/-- Clearance supplied by the two new adjacent rows and two
consecutive columns. The old arms may intersect the strip at z=0. -/
structure Window (A : Set V) (u v a b m n : ℝ) : Prop where
  poly : Poly A
  lt : u<v
  pair : m≠n
  edgeA : ¬span m n a
  edgeB : ¬span m n b
  plane : ∀ x y z, (x,y,z)∈A → 0≤z
  stripe : ∀ x y z, (x,y,z)∈A → span u v x → z=0
  void : ∀ x y, (x,y,0)∈A → ¬span m n y

def joint (u v a b m n x : ℝ) := cap u a m ∪ cap v b n ∪ arch u v m n x
def joints (u v a b m n : ℝ) := tent u a m ∪ tent v b n

variable {A : Set V} {u v a b m n x i j z : ℝ}

theorem span.left (a b : ℝ) : span a b a := ⟨min_le_left ..,le_max_left ..⟩
theorem span.right (a b : ℝ) : span a b b := ⟨min_le_right ..,le_max_right ..⟩

theorem Window.am (f : Window A u v a b m n) : a≠m :=
  fun e => f.edgeA (e.symm ▸ span.left m n)
theorem Window.bn (f : Window A u v a b m n) : b≠n :=
  fun e => f.edgeB (e.symm ▸ span.right m n)

theorem tent_data (r : (i,j,z)∈tent x a b) : i=x ∧ 0≤z ∧ (z=0 → j=a ∨ j=b) := by
  obtain ⟨rfl,t,g,h,rfl,rfl⟩ := arc3_at r
  rw [show blend (peak t) 0 1=peak t by simp [blend]]
  refine ⟨rfl,(peak_bounds g h).1,fun e => ?_⟩
  have g : t=0 ∨ t=3 := by unfold peak at e;grind
  rcases g with rfl|rfl <;> simp

theorem poly_tent (x a b : ℝ) : Poly (tent x a b) :=
  .join (.join (.line ..) (.line ..)) (.line ..)
theorem poly_arch (u v a b x : ℝ) : Poly (arch u v a b x) :=
  .join (.join (.line ..) (.line ..)) (poly_top ..)

theorem arch_base (h : i≠x) (r : (i,j,z)∈arch u v a b x) : z=0 := by
  rcases r with (r|r)|r
  · exact (flat_at r).2.1
  · exact (flat_at r).2.1
  exact (h (top_at zero_le_one r).1).elim

theorem Window.room (w : Window A u v a b m n) (p : x≠u) (q : x≠v)
    (e : ∀ y z, (x,y,z)∉A) : Room (A∪joints u v a b m n) u v m n x := by
  refine ⟨.join w.poly (.join (poly_tent ..) (poly_tent ..)),w.pair,p.symm,q.symm,?_,?_,?_,?_⟩
  · rintro i j z (r|r|r)
    · exact w.plane _ _ _ r
    · exact (tent_data r).2.1
    · exact (tent_data r).2.1
  · rintro i z (r|r|r)
    · exact e _ _ r
    · exact p (tent_data r).1
    · exact q (tent_data r).1
  · rintro i (r|r|r)
    · exact (w.void _ _ r (span.left ..)).elim
    · exact (tent_data r).1
    rcases (tent_data r).2.2 rfl with g|g
    · exact (w.edgeB (g ▸ span.left m n)).elim
    exact (w.pair g).elim
  · rintro i (r|r|r)
    · exact (w.void _ _ r (span.right ..)).elim
    · rcases (tent_data r).2.2 rfl with g|g
      · exact (w.edgeA (g ▸ span.right m n)).elim
      exact (w.pair g.symm).elim
    exact (tent_data r).1

end
end HardPetal.Board
