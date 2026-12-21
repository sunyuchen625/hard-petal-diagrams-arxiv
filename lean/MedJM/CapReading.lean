import CapFiber

namespace HardPetal.Petal.Fill
open AmbientTriangle Vertical Warp Set Board
noncomputable section
variable {n i j k : ℕ} {t r : ℝ} {y : Labels} {A B C : V} {F U D E : Set V}

open Space
variable {K : Set V} {w : Word}

/-- Read ranks directly from the points of the crossing, before
choosing any canonical lift. -/
def Picture.read (p : Picture n K) := scan (2*n+1) (fun i => (p.pass i).2.1)

theorem Picture.read_eq (p : Picture n K) : p.read=scan (2*n+1) p.paint.h := rfl

theorem Picture.draws (p : Picture n K) (h : 1≤n) (g : Row (2*n+1) p.paint.h) :
    Draws p.read K := by
  have k : p.read.length=2*n+1 := scan_length ..
  refine ⟨scan_valid g (by omega),?_⟩
  rw [ite_eq_right (by omega),show p.read.length/2=n by omega]
  exact ⟨⟨p,scan_order g⟩⟩

theorem Picture.distinct (p : Picture n K) (g : Row (2*n+1) p.paint.h) :
    Function.Injective (fun i : Fin (2*n+1) => p.pass i) :=
  fun i j e => Fin.ext (g.uniq i.isLt j.isLt (congrArg (fun t : V => t.2.1) e))

/-- Triangulated caps, a cyclic row of distinct heights and a pencil
suffice. No word, projection equivalence or topological conclusion
is supplied as input. -/
theorem unlabelled (p : Picture n K) (h : 1≤n) (g : Row (2*n+1) p.paint.h) :
    let w := p.read
    IsPetalWord w ∧ w.length=2*n+1 ∧
    (∀ i<2*n+1, w[i]! = rank (2*n+1) (fun j => (p.pass j).2.1) i) ∧
    {x∈K | view x=p.center}=range (fun i : Fin (2*n+1) => p.pass i) ∧
    Function.Injective (fun i : Fin (2*n+1) => p.pass i) ∧
    (∀ a∈K, ∀ b∈K, view a=view b → view a≠p.center → a=b) ∧
    Poly K ∧ Knot K ∧ Iso K (curve w) ∧ Spherical K (curve w) := by
  have a := p.draws h g
  refine ⟨a.1,scan_length ..,?_,p.fiber h g,p.distinct g,fun _ l _ k => p.single h l k,
    a.poly,a.knot,a.to_model,a.spherical⟩
  intro i l
  rw [getElem!_pos _ _ (by rw [Picture.read,scan_length];exact l)]
  simp [Picture.read,scan]

theorem read_back (l : w.length=2*n+1) (g : IsPetalWord w)
    (a : Drawing n (heights w) K) : a.toPicture.read=w := by
  rw [Picture.read_eq,a.order.scan_eq,←l,scan_word g]

end
end HardPetal.Petal.Fill
