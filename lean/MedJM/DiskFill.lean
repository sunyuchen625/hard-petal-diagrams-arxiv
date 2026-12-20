import DiskRadius

/-! The radial extension is globally piecewise affine. The same list
of lifted inequalities works on all faces, including the cone point. -/
namespace HardPetal.Fill
open AmbientTriangle AmbientTriangle.Disk
noncomputable section

def onRim (f : Point → Point) (k : Bool) : Prop :=
  ∃ L : List Piece, ∀ p, edge p →
    (∃ c ∈ L, c.contains (atXY p)) ∧
    ∀ c ∈ L, c.contains (atXY p) → coord k (f p)=c.affine.val (atXY p)

theorem extension {f : Point → Point} {k : Bool} (hf : onRim f k) :
    Polyhedral (fun u => coord k (fill f (xy u))) := by
  obtain ⟨L,hL⟩ := hf
  have surface : Polyhedral (fun u => rad (xy u)) := (PL.x.abs.hi PL.y.abs).polyhedral
  obtain ⟨R,hR,ev⟩ := surface
  refine ⟨R.flatMap (fun c => L.map (Disk.interior c)),?_,?_⟩
  · intro u
    obtain ⟨c,hc,hu⟩ := hR u
    have e : rad (xy u) = c.affine.val u := ev _ hc _ hu
    have exists_dir : ∃ p, edge p ∧ (0<rad (xy u) → p=unscale (rad (xy u)) (xy u)) := by
      by_cases t : 0<rad (xy u)
      · exact ⟨_,direction t,fun _ => rfl⟩
      exact ⟨(1,0),by norm_num [edge,box,rim],fun h => (t h).elim⟩
    obtain ⟨p,hp,eq⟩ := exists_dir
    obtain ⟨d,hd,hw⟩ := (hL p hp).1
    refine ⟨_,List.mem_flatMap.mpr ⟨c,hc,List.mem_map.mpr ⟨d,hd,rfl⟩⟩,
      (interior_iff _ _ _).mpr ⟨⟨hu,e ▸ (radial _).1⟩,?_⟩⟩
    intro a ha
    rcases (nonneg (xy u)).eq_or_lt with z|pos
    · rw [(origin_zero _ a _ (e.symm.trans z.symm) (e ▸ (radial _).1)).1]
    rw [lift_eval _ _ _ (e ▸ pos),←e,←eq pos]
    exact mul_nonneg pos.le (hw _ ha)
  · intro t ht u hu
    obtain ⟨c,hc,v⟩ := List.mem_flatMap.mp ht
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp v
    obtain ⟨⟨h₁,h₂⟩,h₃⟩ := (interior_iff _ _ _).mp hu
    have e : rad (xy u) = c.affine.val u := ev _ hc _ h₁
    change coord k (fill f (xy u)) = (liftForm c.affine d.affine).val u
    rcases (nonneg (xy u)).eq_or_lt with z|pos
    · obtain ⟨zero,orig⟩ := origin_zero _ d.affine _ (e.symm.trans z.symm) h₂
      rw [zero,fill,←z,vanishes,orig]
      cases k <;> rfl
    have m : d.contains (atXY (unscale (rad (xy u)) (xy u))) := by
      intro a ha
      have hv := h₃ a ha
      rwa [lift_eval _ _ _ (e ▸ pos),←e,mul_nonneg_iff_of_pos_left pos] at hv
    rw [lift_eval _ _ _ (e ▸ pos),←e,← (hL _ (direction pos)).2 d hd m,formula f pos]
    cases k <;> rfl

theorem restrict {f : Point → Point} {k : Bool}
    (h : Polyhedral (fun u => coord k (f (xy u)))) : onSquare f k := by
  obtain ⟨L,c,v⟩ := h
  exact ⟨L,fun p _ => ⟨c (atXY p),fun d hd => v d hd (atXY p)⟩⟩

end
end HardPetal.Fill
#print axioms HardPetal.Fill.extension
