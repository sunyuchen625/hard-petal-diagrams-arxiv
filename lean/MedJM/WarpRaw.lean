import WarpColumn

namespace HardPetal.Warp
open AmbientTriangle Vertical Set
noncomputable section

variable {N : ℕ} (g : Loom N)
namespace Loom

def cell (i : ℕ) := bar (g.c i) (g.c (i+2)) (tick i) 0 ∪
    rail (g.c i) 1 (tick i) (tick (past N i))

theorem arm {i : ℕ} (h : i<N) (a : i≤1) :
    (g.down i a).initial=rail (g.c i) 1 (tick i) (tick (past N i)) := by
  rw [earlier g.big h,ite_eq_left (by omega)]
  rfl

theorem core {i : ℕ} (h : i<N) (a : 2≤ i) :
    g.link 0 i = rail (g.c i) 1 (tick i) (tick (past N i)) := by
  have t : tick (i-2)=tick i-8 := by
    have u := tick_add (i-2) 2
    rw [Nat.sub_add_cancel a,tick_two] at u
    linarith
  rw [earlier g.big h,ite_eq_right (by omega),t,turn _ _ (tick i),link,low,high,
    ite_eq_left h,ite_eq_right (by omega),sub_zero,add_zero]

theorem raw_iff (p : V) :
    p∈g.raw ↔ ∃ i<N, p∈g.cell i := by
  have := g.big
  rw [raw,g.arm (by omega),g.arm (by omega)]
  constructor
  · rintro (((h|h)|h)|h)
    · obtain ⟨i,m,r⟩ := mem_iUnion₂.mp h
      exact ⟨i,m,.inl r⟩
    · obtain ⟨i,⟨k,m⟩,r⟩ := mem_iUnion₂.mp h
      exact ⟨i,m,.inr (g.core m k ▸ r)⟩
    · exact ⟨0,by omega,.inr h⟩
    · exact ⟨1,by omega,.inr h⟩
  · rintro ⟨i,h,r|r⟩
    · exact .inl (.inl (.inl (mem_iUnion₂.mpr ⟨i,h,r⟩)))
    · have : 2≤ i ∨ i=0 ∨ i=1 := by omega
      rcases this with k|rfl|rfl
      · rw [←g.core h k] at r
        exact .inl (.inl (.inr (mem_iUnion₂.mpr ⟨i,⟨k,h⟩,r⟩)))
      · exact .inl (.inr r)
      · exact .inr r

end Loom

end
end HardPetal.Warp
