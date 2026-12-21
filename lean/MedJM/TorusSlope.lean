import TorusVisit

namespace HardPetal.Torus
open AmbientTriangle Warp Set
noncomputable section


variable {k q : ℕ} {b : Bool} {s : ℝ}

theorem passes (a : 0≤s) (u : s≤period (2*k+1)) (b : Bool) :
    strands (2*k+1) b s =
      {surface (2*k+1) (track (2*k+1) b s),
       surface (2*k+1) (track (2*k+1) b (s+period (2*k+1)))} := by
  rw [change_lane a u b,track,running u]
  simp only [surface,Cycle.mark _ a u]
  rfl

theorem image_track (k : ℕ) (b : Bool) :
    (surface (2*k+1) ∘ track (2*k+1) b) '' Icc 0 (2*period (2*k+1))=
      closed (List.replicate (2*k+1) b) := by
  ext x
  rw [traced]
  constructor
  · rintro ⟨t,⟨a,v⟩,rfl⟩
    rcases le_total t (period (2*k+1)) with l|l
    · exact ⟨t,a,l,by rw [passes a l]; exact .inl rfl⟩
    · have u : 0≤t-period (2*k+1) := by linarith
      have h : t-period (2*k+1) ≤ period (2*k+1) := by linarith
      refine ⟨_,u,h,?_⟩
      rw [passes u h,sub_add_cancel]
      exact .inr rfl
  · rintro ⟨s,a,u,r⟩
    rw [passes a u,mem_insert_iff,mem_singleton_iff] at r
    rcases r with rfl|rfl
    · exact ⟨s,⟨a,by linarith⟩,rfl⟩
    · exact ⟨s+period (2*k+1),⟨by linarith,by linarith⟩,rfl⟩

instance double_period (q : ℕ) : Fact (0<2*period q) :=
  ⟨by linarith [(long_period q).out]⟩

def curve (q : ℕ) (b : Bool) :=
  AddCircle.liftIco (2*period q) 0 (track q b)

theorem curve_cont (q : ℕ) (b : Bool) : Continuous (curve q b) :=
  AddCircle.liftIco_continuous (by simpa only [zero_add] using return_point q b)
    (track_cont q b).continuousOn

theorem curve_at (l : 0≤s) (u : s≤2*period q) (b : Bool) :
    curve q b s=track q b s := by
  rcases u.eq_or_lt with rfl|r
  · rw [AddCircle.coe_period,←return_point,←AddCircle.coe_zero]
    exact AddCircle.liftIco_coe_apply (by simp [(double_period q).out])
  · exact AddCircle.liftIco_coe_apply (by simp [l,r])

theorem curve_embed (k : ℕ) (b : Bool) :
    Topology.IsClosedEmbedding (curve (2*k+1) b) := by
  let _ := circle_compact (2*period (2*k+1))
  apply (curve_cont ..).isClosedEmbedding
  intro x y
  obtain ⟨s,a,l,rfl⟩ := Cycle.special x
  obtain ⟨t,c,r,rfl⟩ := Cycle.special y
  rw [curve_at a l.le,curve_at c r.le]
  intro h
  rw [simple b a l c r h]

theorem curve_range (k : ℕ) (b : Bool) :
    range (surface (2*k+1) ∘ curve (2*k+1) b)=closed (List.replicate (2*k+1) b) := by
  rw [←image_track]
  ext x
  constructor
  · rintro ⟨t,rfl⟩
    obtain ⟨s,l,h,rfl⟩ := Cycle.special t
    exact ⟨s,⟨l,h.le⟩,by rw [Function.comp_apply,Function.comp_apply,curve_at l h.le]⟩
  · rintro ⟨s,⟨l,h⟩,rfl⟩
    exact ⟨↑s,by rw [Function.comp_apply,Function.comp_apply,curve_at l h]⟩

end
end HardPetal.Torus
