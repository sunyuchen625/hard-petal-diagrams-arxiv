import ClosedBraid
import CircleDomain

/-! The seam relations actually join the prescribed core arcs. -/
namespace HardPetal.Surface
open PetalProjection PetalProjection.Ribbon
noncomputable section
variable {S : Type*} [TopologicalSpace S] {m : ℕ} {t : Dart m → Dart m}

theorem firstEdge (p : Atlas t S) (d : Dart m) (k : Kind) (s : Side) :
    p.draw (point (d,k,s) start) = p.draw (point (opposite t (d,k,s)) stop) := by
  rw [p.edge,show reverse start=stop by ext; simp [start,stop,reverse]]

theorem lastEdge (p : Atlas t S) (d : Dart m) (k : Kind) (s : Side) :
    p.draw (point (d,k,s) stop) = p.draw (point (opposite t (d,k,s)) start) := by
  rw [p.edge,show reverse stop=start by ext; simp [start,stop,reverse]]

theorem across (p : Atlas t S) (d : Dart m) :
    p.draw (ray d false start)=p.draw (ray (t d) false start) := by
  have a := lastEdge p d .diskL .c
  have b := lastEdge p d .gap .c
  have c := lastEdge p (t d) .diskR .c
  simp only [Ribbon.opposite] at a b c
  simp [point,side,start,stop,ray] at a b c ⊢
  exact a.trans (b.trans c)

theorem crossJoin {v o : Fin m → Bool} (p : Atlas (vertexTurn v o) S) (d : Dart m) :
    p.draw (ray d false start)=p.draw (ray ⟨d.label,d.firstPass,!d.outgoing⟩ false start) := by
  have a := (across p d).trans (across p (vertexTurn v o d))
  rwa [twice] at a

theorem portJoin (p : Atlas t S) (d : Dart m) :
    p.draw (ray d false stop)=p.draw (ray d true start) := by
  have a := firstEdge p d .diskL .b
  have b := firstEdge p d .bandL .a
  simp only [Ribbon.opposite] at a b
  simp [point,side,start,stop,ray] at a b ⊢
  exact a.trans b

theorem midJoin (p : Atlas t S) (d : Dart m) :
    p.draw (ray d true stop)=p.draw (ray (edgeMate d) true stop) := by
  have a := firstEdge p d .innerL .b
  have b := firstEdge p (edgeMate d) .innerR .c
  simp only [Ribbon.opposite] at a b
  simp [point,side,start,stop,ray] at a b ⊢
  exact a.trans b

end
end HardPetal.Surface
