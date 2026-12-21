import PetalProjection
import PolygonalChord

namespace HardPetal.Petal.Fill
open AmbientTriangle Vertical Warp Set Board
noncomputable section
variable {n i j k : ℕ} {t r : ℝ} {y : Labels} {A B C : V} {F U D E : Set V}

open PetalProjection

/-- Areas are computed in (z,x), the plane of the projection. -/
def area (A B C : V) := (B.2.2-A.2.2)*(C.1-A.1) - (B.1-A.1)*(C.2.2-A.2.2)

theorem list_of_poly (g : Poly F) : ∃ L, carriers L=F := by
  induction g with
  | empty => exact ⟨[],by ext;simp [carriers]⟩
  | line a b => exact ⟨[(a,b)],by ext;simp [carriers,arc]⟩
  | join _ _ h k =>
    obtain ⟨l,rfl⟩ := h
    obtain ⟨m,rfl⟩ := k
    exact ⟨l++m,by ext;simp [carriers,or_and_right,exists_or]⟩

theorem keep (g : RelMove F U D) (a : Poly F) (b : Poly U) : Iso (F∪U) (F∪D) := by
  have f : (fun p : V => (g.H (1,p)).2) '' F=F := by
    exact (Set.image_congr (g:=id) (fun p h => congrArg Prod.snd (g.fixed 1 p h))).trans (image_id _)
  have k : RelMove F (F∪U) (F∪D) :=
    ⟨g.H,g.level,g.forward,g.backward,g.start,g.fixed,by rw [image_union,f,g.finish]⟩
  exact Cutoff.compact k (compact_poly (a.join b))

/-- The relative triangle move for a nondegenerate projected triangle,
with arbitrary vertex heights and an arbitrary polygonal exterior. -/
theorem triangle (h : area A B C≠0) (a : Poly F)
    (b : ∀ x∈F, x∈convexTri A B C → x=A ∨ x=B) :
    Iso (F∪(arc A C∪arc C B)) (F∪arc A B) := by
  let u := (B.2.1-A.2.1)*(C.2.2-A.2.2) - (B.2.2-A.2.2)*(C.2.1-A.2.1)
  let v := (B.1-A.1)*(C.2.1-A.2.1) - (B.2.1-A.2.1)*(C.1-A.1)
  have k : u*u + area A B C*area A B C + v*v ≠ 0 := by
    linarith [sq_nonneg u,sq_nonneg v,sq_pos_of_ne_zero h]
  obtain ⟨L,rfl⟩ := list_of_poly a
  obtain ⟨g,_⟩ := triangleMove A B C k L b
  exact keep g a (.join (.line ..) (.line ..))

end
end HardPetal.Petal.Fill
