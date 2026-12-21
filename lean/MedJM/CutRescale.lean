import CutTrace

namespace HardPetal.Petal.Fill.Cut
open AmbientTriangle Vertical Warp Set Board Roof
noncomputable section
variable {n i j k : ℕ} {d : Labels} {A B C X : V} {K U D : Set V}
  {x z r t s u δ : ℝ}

namespace Germs
variable {g : Germs n}

def dye (g : Germs n) (δ : ℝ) : Paint where
  h := g.h
  l i := (g.point i 0 δ).2.1
  r i := (g.point i 1 δ).2.1

def zoom (n : ℕ) (a : 0<δ) : Frame :=
  ⟨n-δ*n,0,δ,a⟩

theorem left (g : Germs n) (a : 0<δ) (i : ℕ) :
    (zoom n a).apply (L n g.d (g.dye δ) i)=g.point i 0 δ := by
  simp [Frame.apply,zoom,L,dye,point,polar,blend];ring

theorem right (g : Germs n) (a : 0<δ) (i : ℕ) :
    (zoom n a).apply (R n g.d (g.dye δ) i)=g.point i 1 δ := by
  simp [Frame.apply,zoom,R,dye,point,polar,blend];ring

theorem center (a : 0<δ) (n : ℕ) (x : ℝ) : (zoom n a).apply (apex n x)=apex n x := by
  simp [Frame.apply,zoom,apex]

theorem rescale (g : Germs n) (a : 0<δ) :
    (zoom n a).apply '' sketch n g.d (g.dye δ) =
      g.short δ ∪ ⋃ i∈slots (2*n+1), g.bridge i δ := by
  simp only [short,arm,bridge,sketch,spokeSet,spoke,beam,image_union,image_iUnion,
    Frame.segment,center,left,right,(show (g.dye δ).h=g.h from rfl),
    fun i => (g.point_zero i).1,fun i => (g.point_zero i).2]

end Germs

end
end HardPetal.Petal.Fill.Cut
