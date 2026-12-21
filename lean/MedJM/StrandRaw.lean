import StrandSigns
import BoardDoubling

namespace HardPetal.Strand
open AmbientTriangle Vertical Warp Set
noncomputable section
variable {N D i j k : ℕ} {A B : Set V}

variable (g : Web N D)
namespace Web

def cell (i : ℕ) := bar (g.c i) (g.c (i+D)) (tick i) 0 ∪
    rail (g.c i) 1 (tick i) (tick (past N D i))

theorem arm {i : ℕ} (h : i<N) (a : i<D) :
    g.start i=rail (g.c i) 1 (tick i) (tick (past N D i)) := by
  rw [earlier g.less h,ite_eq_left (by omega)]
  rfl

theorem core {i : ℕ} (h : i<N) (a : D≤ i) :
    g.link 0 i = rail (g.c i) 1 (tick i) (tick (past N D i)) := by
  rw [earlier g.less h,ite_eq_right (by omega),turn _ _ (tick i),link,low,high,Loom.high,
    ite_eq_left h,ite_eq_right (by omega),sub_zero,add_zero]

theorem raw_iff (p : V) :
    p∈g.raw ↔ ∃ i<N, p∈g.cell i := by
  have := g.less
  constructor
  · rintro ((h|h)|h)
    · obtain ⟨i,m,r⟩ := mem_iUnion₂.mp h
      exact ⟨i,m,.inl r⟩
    · obtain ⟨i,⟨k,m⟩,r⟩ := mem_iUnion₂.mp h
      exact ⟨i,m,.inr (g.core m k ▸ r)⟩
    · obtain ⟨i,k,r⟩ := mem_iUnion₂.mp h
      have m := lt_trans (show i<D from k) g.less
      exact ⟨i,m,.inr (g.arm m k ▸ r)⟩
  · rintro ⟨i,h,r|r⟩
    · exact .inl (.inl (mem_iUnion₂.mpr ⟨i,h,r⟩))
    · rcases lt_or_ge i D with k|k
      · rw [←g.arm h k] at r
        exact .inr (mem_iUnion₂.mpr ⟨i,k,r⟩)
      rw [←g.core h k] at r
      exact .inl (.inr (mem_iUnion₂.mpr ⟨i,⟨k,h⟩,r⟩))

end Web

end
end HardPetal.Strand
