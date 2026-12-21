import StrandSlant

namespace HardPetal.Strand
open AmbientTriangle Vertical Warp Set
noncomputable section
variable {N D i j k : ℕ} {A B : Set V}

variable (g : Web N D)
namespace Web

open Loom (strip zone before untilRow gap_len before_next)

theorem span (x : ℝ) (l : k≤ i) (a : i≤N) :
    ∀ p, p∈rail x 1 (before k) (untilRow N i) ↔
      (∃ t, k≤t ∧ t≤ i ∧ p∈strip N t x) ∨ (∃ t, k≤t ∧ t< i ∧ p∈zone t x) := by
  induction i, l using Nat.le_induction with
  | base =>
    intro p
    simp only [strip]
    constructor
    · intro e;exact .inl ⟨k,le_refl _,le_refl _,e⟩
    rintro (⟨t,g,h,c⟩|⟨t,g,h,c⟩)
    · rwa [le_antisymm g h]
    omega
  | succ i u ih =>
    have t : i<N := by omega
    have e : untilRow N i=tick i-1 := ite_eq_left t
    have b := gap_len a
    rw [before_next] at b
    have c : before k<tick i-1 := by
      have k' : k<N := by omega
      have v := gap_len k'.le
      rw [show untilRow N k=tick k-1 from ite_eq_left k'] at v
      linarith [tick_mono u]
    intro p
    rw [divide _ _ (b:=tick i+1) (by linarith) b.le,divide _ _ c.le (by linarith),
      ←e,mem_union,mem_union,ih t.le]
    have q : rail x 1 (untilRow N i) (tick i+1)=zone i x := by rw [e];rfl
    have w : rail x 1 (tick i+1) (untilRow N (i+1))=strip N (i+1) x := by
      rw [strip,before_next]
    rw [q,w]
    constructor
    · rintro (((⟨t,k,l,m⟩|⟨t,k,l,m⟩)|m)|m)
      · exact .inl ⟨_,k,by omega,m⟩
      · exact .inr ⟨_,k,by omega,m⟩
      · exact .inr ⟨_,u,by omega,m⟩
      exact .inl ⟨i+1,by omega,le_rfl,m⟩
    rintro (⟨j,k,l,m⟩|⟨j,k,l,m⟩)
    · rcases l.eq_or_lt with rfl|l
      · exact .inr m
      exact .inl (.inl (.inl ⟨_,k,by omega,m⟩))
    rcases (show j≤ i by omega).eq_or_lt with rfl|l
    · exact .inl (.inr m)
    exact .inl (.inl (.inr ⟨_,k,l,m⟩))

def gaps := ⋃ i∈Iic N, ⋃ j∈Ico i (i+D), strip N i (g.c j)
def still := ⋃ i∈Iio N, ⋃ j∈Ioo i (i+D), zone i (g.c j)

theorem bottom (D j : ℕ) : low D 1 j=before (j+1-D) := by
  by_cases e : j<D
  · simp [low,e,show j+1-D=0 by omega,before]
  rw [low,ite_eq_right e,show j+1-D=j-D+1 by omega,before_next]

theorem top (N j : ℕ) : high N 1 j=untilRow N (min N j) := by
  unfold untilRow high Loom.high
  split_ifs <;> first | omega | rw [min_eq_right (by omega)] | rfl

theorem rails_eq : g.allRails 1=g.gaps∪g.still := by
  ext p
  simp only [allRails,gaps,still,link,top,bottom,mem_iUnion,mem_union,mem_Iio,mem_Iic,mem_Ico,mem_Ioo]
  have c := g.count
  constructor
  · rintro ⟨j,l,m⟩
    rw [span _ (by omega) (min_le_left ..)] at m
    rcases m with ⟨i,a,b,t⟩|⟨i,a,b,t⟩
    · exact .inl ⟨i,by omega,j,⟨by omega,by omega⟩,t⟩
    exact .inr ⟨i,by omega,j,⟨by omega,by omega⟩,t⟩
  rintro (⟨i,h,j,⟨a,b⟩,t⟩|⟨i,h,j,⟨a,b⟩,t⟩)
  · exact ⟨j,by omega,(span _ (by omega) (min_le_left ..) p).mpr (.inl ⟨i,by omega,by omega,t⟩)⟩
  exact ⟨j,by omega,(span _ (by omega) (min_le_left ..) p).mpr (.inr ⟨i,by omega,by omega,t⟩)⟩

end Web

end
end HardPetal.Strand
