import TorusTile

namespace HardPetal.Torus
open AmbientTriangle Warp Set
noncomputable section

open Vertical
variable {t y : ℝ} {b : Bool} {p : V}

theorem top_wire (h : t-1≤y) (k : y≤t+1) :
    top b t y∈bar (fromLane b) (fromLane (!b)) t 1 := by
  rcases le_total y (t-1/2) with e|e
  · refine .inl (.inl (interp.mpr ⟨2*(y-t+1),by linarith,by linarith,?_⟩))
    rw [top_start h e,stay]; unfold blend; congr 1; congr 1 <;> ring
  rcases le_total y (t+1/2) with f|f
  · refine .inl (.inr (interp.mpr ⟨y-t+1/2,by linarith,by linarith,?_⟩))
    rw [top_mid e f,stay]; unfold blend; congr 1; congr 1; ring
  · refine .inr (interp.mpr ⟨2*(y-t)-1,by linarith,by linarith,?_⟩)
    rw [top_stop f k,stay]; unfold blend; congr 1; congr 1 <;> ring

theorem bottom_wire (h : t-1≤y) (k : y≤t+1) :
    bottom b t y∈arc (fromLane (!b),t-1,1) (fromLane b,t+1,1) := by
  refine interp.mpr ⟨(y-t+1)/2,by linarith,by linarith,?_⟩
  rw [bottom,stay]; unfold blend; congr 1; congr 1;ring

theorem tile_iff :
    p∈tile t b ↔ ∃ y, t-1≤y ∧ y≤t+1 ∧ p∈({top b t y,bottom b t y} : Set V) := by
  constructor
  · intro h
    simp only [tile,bar,mem_union,interp,stay] at h
    rcases h with ((⟨r,l,u,rfl⟩|⟨r,l,u,rfl⟩)|⟨r,l,u,rfl⟩)|⟨r,l,u,rfl⟩
    · refine ⟨blend r (t-1) (t-1/2),by unfold blend;linarith,by unfold blend;linarith,.inl ?_⟩
      rw [top_start (by unfold blend;linarith) (by unfold blend;linarith)]
      unfold blend; congr 1;congr 1;ring
    · refine ⟨blend r (t-1/2) (t+1/2),by unfold blend;linarith,by unfold blend;linarith,.inl ?_⟩
      rw [top_mid (by unfold blend;linarith) (by unfold blend;linarith)]
      congr 2;unfold blend;ring
    · refine ⟨blend r (t+1/2) (t+1),by unfold blend;linarith,by unfold blend;linarith,.inl ?_⟩
      rw [top_stop (by unfold blend;linarith) (by unfold blend;linarith)]
      unfold blend; congr 1;congr 1;ring
    · refine ⟨blend r (t-1) (t+1),by unfold blend;linarith,by unfold blend;linarith,.inr ?_⟩
      change _=bottom b t _
      rw [bottom]
      congr 2;unfold blend;ring
  · rintro ⟨y,l,h,e⟩
    rw [mem_insert_iff,mem_singleton_iff] at e
    rcases e with rfl|rfl
    · exact .inl (top_wire l h)
    · exact .inr (bottom_wire l h)

end
end HardPetal.Torus
