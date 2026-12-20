import RibbonClock

namespace HardPetal.Tour
open PetalProjection PetalProjection.Ribbon Surface Set
noncomputable section
variable {m : ℕ}

theorem visit_all {j : ℕ} (h : j<2*m) :
    ∃ d : Dart m, d.outgoing=true ∧ visit d=j := by
  by_cases e : j<m
  · exact ⟨⟨⟨j,e⟩,true,true⟩,rfl,rfl⟩
  exact ⟨⟨⟨j-m,by omega⟩,false,true⟩,rfl,by simp [visit]; omega⟩

theorem delay_all {x : ℝ} (h : 0≤x) (k : x≤2) :
    ∃ i r, delay i r=x := by
  rcases le_total x 1 with m|m
  · exact ⟨false,⟨x,h,m⟩,by simp [delay]⟩
  exact ⟨true,⟨x-1,sub_nonneg.mpr m,by linarith⟩,by simp [delay]⟩

theorem phase_all (d : Dart m) (o : d.outgoing=true) {x : ℝ} (h : 0≤x) (k : x≤4) :
    ∃ e i r, sourceDart e=d ∧ phase e i r=x := by
  rcases le_total x 2 with z|z
  · obtain ⟨i,r,v⟩ := delay_all h z
    exact ⟨d,i,r,by simp [sourceDart,o],by simp [phase,o,v]⟩
  obtain ⟨i,r,v⟩ := delay_all (sub_nonneg.mpr k) (by linarith : 4-x≤2)
  exact ⟨edgeMate d,i,r,by simp [sourceDart,o,outgoing,mateTwice],
    by simp [phase,outgoing,o,v]⟩

theorem period_pos (hm : 0<m) : 0<period m := by unfold period; positivity

theorem clock_onto (hm : 0<m) : Function.Surjective (time (m:=m)) := by
  let _ : Fact (0<period m) := ⟨period_pos hm⟩
  intro x
  let y := AddCircle.equivIco (period m) 0 x
  have h : 0≤y.val := y.property.1
  have k : y.val<4*(2*(m:ℝ)) := by simpa [period] using y.property.2
  let j := ⌊y.val/4⌋₊
  have v : j<2*m := (Nat.floor_lt (by linarith : 0≤y.val/4)).mpr (by push_cast; linarith)
  obtain ⟨d,o,m⟩ := visit_all v
  have l := Nat.floor_le (by linarith : 0≤y.val/4)
  have u := Nat.lt_floor_add_one (y.val/4)
  obtain ⟨e,i,r,a,b⟩ := phase_all d o (x:=y.val-4*(j:ℝ))
    (by unfold j; linarith) (by unfold j; linarith)
  refine ⟨unit e i r,?_⟩
  change ((tick e i r : ℝ) : AddCircle (period _))=x
  rw [tick,a,b,m,add_sub_cancel]
  exact AddCircle.coe_equivIco

theorem limit (d : Dart m) (i : Bool) (r : UnitSeg) :
    0 ≤ phase d i r ∧ phase d i r≤4 := by
  have h := r.property.1
  have k := r.property.2
  unfold phase delay
  split <;> split <;> constructor <;> linarith

theorem before {d : Dart m} {i : Bool} {r : UnitSeg} (a : phase d i r<4) :
    tick d i r∈Ico 0 (0+period m) := by
  have t : (visit (sourceDart d) : ℝ)+1≤2*m := by
    exact_mod_cast Nat.succ_le_of_lt (visit_lt (sourceDart d))
  have g := (limit d i r).1
  rw [tick,period]
  exact ⟨by positivity,by linarith⟩

end
end HardPetal.Tour
