import WarpRead

namespace HardPetal.Warp
open AmbientTriangle Vertical Set
noncomputable section

def centers : ℕ → List Bool → Schedule
  | _, [] => []
  | i, s::w => (tick i,s)::centers (i+1) w

theorem centers_spaced (i : ℕ) (w : List Bool) :
    Spaced (tick (i+w.length)) (Loom.before i) (centers i w) := by
  induction w generalizing i with
  | nil =>
    rw [centers,Spaced,List.length_nil,Nat.add_zero]
    exact (Loom.gap_len (le_refl i)).trans_le (Loom.slot_next (le_refl i)).2
  | cons s w ih =>
    rw [centers,Spaced,List.length_cons,show i+(w.length+1)=i+1+w.length by omega]
    refine ⟨?_,by simpa only [Loom.before_next] using ih (i+1)⟩
    have h := Loom.gap_len (show i≤ i+1 by omega)
    rwa [Loom.untilRow,Loom.high,ite_eq_left (by omega)] at h

theorem centers_signs (i : ℕ) (w : List Bool) : (centers i w).map Prod.snd=w := by
  induction w generalizing i with
  | nil => rfl
  | cons s w ih => simp [centers,ih]

/-- A fixed polygonal closure, with one crossing per letter, and
equal spacing. Its coordinates depend only on the signed word. -/
def closed (w : List Bool) := route (tick w.length) (-4) (centers 0 w) ∪
    close (-4) (tick w.length)

variable {N : ℕ} (g : Loom N)
namespace Loom

def word := (List.range N).filterMap g.signed

theorem read : (g.list 0).map Prod.snd=g.word := by
  rw [list,word,Nat.sub_zero,List.range_eq_range',List.map_filterMap]
  apply List.filterMap_congr
  intro i _
  simp [event]

theorem at_zero : g.trimmed = g.rest 0 ∪ close (-4) (tick N) := by
  suffices h : (⋃ i∈Ico 0 N, g.sound i) =
      (⋃ i∈Iio N, g.stage i) ∪ g.waiting by
    have e : Icc 0 N=Iic N := by ext; simp
    rw [trimmed,rest,h,e]
    change _= (_ ∪ parallels N) ∪ closing N
    ac_rfl
  ext x
  simp only [waiting,mem_union,mem_iUnion,mem_Iio,mem_Ico,Nat.zero_le,true_and]
  constructor
  · rintro ⟨i,h,u⟩
    rw [←g.sounds h] at u
    exact u.elim (fun t => .inl ⟨i,h,t⟩) (fun t => .inr ⟨i,h,t⟩)
  · rintro (⟨i,h,r⟩|⟨i,h,r⟩)
    · exact ⟨i,h,by rw [←g.sounds h]; exact .inl r⟩
    · exact ⟨i,h,by rw [←g.sounds h]; exact .inr r⟩

theorem to_closed : Iso g.raw (closed g.word) := by
  obtain ⟨h,m⟩ := g.rest_eq (Nat.zero_le N)
  have u := centers_spaced 0 g.word
  rw [Nat.zero_add] at u
  apply g.tighten.trans
  rw [g.at_zero,m,closed]
  exact (stretch_route h u (g.read.trans (centers_signs _ _).symm)).close

end Loom

end
end HardPetal.Warp
