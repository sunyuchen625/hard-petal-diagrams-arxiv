import WarpSlant

namespace HardPetal.Warp
open AmbientTriangle Vertical Set
noncomputable section

variable {N : ℕ} (g : Loom N)
namespace Loom

/-- Before column i both lanes are straight. The cut is one gap
before column zero and one gap after the last column. -/
def before (i : ℕ) := if i=0 then (-4 : ℝ) else tick i-3
def untilRow (N i : ℕ) := high N 1 i

def strip (N i : ℕ) (x : ℝ) := rail x 1 (before i) (untilRow N i)
def zone (i : ℕ) (x : ℝ) := rail x 1 (tick i-1) (tick i+1)
def gaps := ⋃ i∈Iic N, strip N i (g.c i) ∪ strip N i (g.c (i+1))
def still := ⋃ i∈Iio N, zone i (g.c (i+1))

theorem bottom (i : ℕ) : low 1 (i+1)=before i := by
  by_cases e : i=0
  · simp [e,low,before]
  · rw [low,ite_eq_right (by omega),tick_add,tick_one,before,ite_eq_right e]
    ring

theorem before_next (i : ℕ) : before (i+1)=tick i+1 := by
  rw [before,ite_eq_right (by omega),tick_add,tick_one]
  ring

theorem slot_next {i : ℕ} (h : i≤N) :
    tick i-1≤untilRow N i ∧ untilRow N i≤tick i := by
  unfold untilRow high
  split
  · exact ⟨le_rfl,by linarith⟩
  · obtain rfl : i=N := by omega
    constructor <;> linarith

theorem gap_len {i : ℕ} (h : i≤N) : before i < untilRow N i := by
  have := slot_next h
  unfold before
  split
  · next e => subst i; rw [tick_zero] at this; linarith
  · linarith

theorem partition {i : ℕ} (h : i<N) :
    g.link 1 (i+1) = strip N i (g.c (i+1)) ∪ zone i (g.c (i+1)) ∪
      strip N (i+1) (g.c (i+1)) := by
  have a := (gap_len h.le)
  have b := (gap_len (Nat.succ_le_of_lt h))
  have e : untilRow N i=tick i-1 := ite_eq_left h
  rw [e] at a
  rw [before_next] at b
  rw [link,bottom]
  change rail _ _ _ (untilRow N (i+1))=_
  rw [divide _ _ (b:=tick i+1) (by linarith) b.le,divide _ _ a.le (by linarith)]
  unfold strip zone
  rw [e,before_next]

theorem rails_eq : g.allRails 1 = g.gaps ∪ g.still := by
  have big := g.big
  have a : g.link 1 0=strip N 0 (g.c 0) := by rfl
  have b : g.link 1 (N+1)=strip N N (g.c (N+1)) := by
    simp only [link,strip,bottom,untilRow,high,ite_eq_right (show ¬N+1<N by omega),
      ite_eq_right (show ¬N<N by omega)]
  ext p
  constructor
  · intro e
    obtain ⟨j,hj,k⟩ := mem_iUnion₂.mp e
    change j≤N+1 at hj
    rcases j with _|i
    · exact .inl (mem_iUnion₂.mpr ⟨0,Nat.zero_le _,.inl (a ▸ k)⟩)
    · by_cases h : i=N
      · subst i
        exact .inl (mem_iUnion₂.mpr ⟨N,le_refl N,.inr (b ▸ k)⟩)
      · rw [g.partition (show i<N by omega)] at k
        rcases k with (r|r)|r
        · exact .inl (mem_iUnion₂.mpr ⟨i,show i≤N by omega,.inr r⟩)
        · exact .inr (mem_iUnion₂.mpr ⟨i,show i<N by omega,r⟩)
        · exact .inl (mem_iUnion₂.mpr ⟨i+1,show i+1≤N by omega,.inl r⟩)
  · intro e
    apply mem_iUnion₂.mpr
    rcases e with k|k
    · obtain ⟨i,h,v|v⟩ := mem_iUnion₂.mp k
      · change i≤N at h
        refine ⟨i,show i≤N+1 by omega,?_⟩
        cases i with
        | zero => rwa [a]
        | succ j => rw [g.partition (show j<N by omega)]; exact .inr v
      · change i≤N at h
        refine ⟨i+1,show i+1≤N+1 by omega,?_⟩
        rcases h.eq_or_lt with rfl|m
        · rwa [b]
        · rw [g.partition m]; exact .inl (.inl v)
    · obtain ⟨i,h,v⟩ := mem_iUnion₂.mp k
      change i<N at h
      refine ⟨i+1,show i+1≤N+1 by omega,?_⟩
      rw [g.partition h]; exact .inl (.inr v)

end Loom

end
end HardPetal.Warp
