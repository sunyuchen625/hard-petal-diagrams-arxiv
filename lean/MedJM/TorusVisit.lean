import TorusTurns

namespace HardPetal.Torus
open AmbientTriangle Warp Set
noncomputable section

variable {q k : ℕ} {s t : ℝ} {b : Bool}

theorem return_point (q : ℕ) (b : Bool) : track q b 0=track q b (2*period q) := by
  have zero : (↑(8*(count q b:ℝ)):Mer)=0 :=
    (AddCircle.coe_eq_zero_iff _).mpr ⟨count q b,by rw [zsmul_eq_mul,mul_comm]⟩
  have z : (↑(2*period q):Lon q)=0 := by
    rw [two_mul,AddCircle.coe_add,AddCircle.coe_period,add_zero]
  rw [track,track,(displacements q b).1,(displacements q b).2,z,zero,
    AddCircle.coe_zero,AddCircle.coe_zero]

theorem not_half (x : ℝ) : (↑x:Mer)≠↑(x+4) := by
  have e : (↑(4:ℝ):Mer)≠0 := by
    have h := AddCircle.coe_eq_coe_iff_of_mem_Ico
      (p:=(8:ℝ)) (a:=0) (x:=4) (y:=0) (by norm_num) (by norm_num)
    rw [AddCircle.coe_zero] at h
    exact fun m => (by norm_num : (4:ℝ)≠0) (h.mp m)
  rw [AddCircle.coe_add]
  intro k
  exact e (add_left_cancel (k.symm.trans (add_zero _).symm))

theorem apart (a : 0≤s) (l : s<period (2*k+1)) (c : 0≤t) (r : t<period (2*k+1))
    (b : Bool) :
    track (2*k+1) b s ≠ track (2*k+1) b (t+period (2*k+1)) := by
  rw [change_lane c r.le,track]
  intro h
  obtain ⟨x,y⟩ := Prod.mk.inj h
  obtain rfl := (AddCircle.coe_eq_coe_iff_of_mem_Ico
    (a:=0) ⟨a,by simpa⟩ ⟨c,by simpa⟩).mp x
  exact not_half _ y

theorem one_lap (b : Bool) (a : 0≤s) (l : s<period q) (c : 0≤t) (r : t<period q)
    (h : track q b s=track q b t) : s=t :=
  (AddCircle.coe_eq_coe_iff_of_mem_Ico (p:=period q) (a:=0)
    ⟨a,by simpa⟩ ⟨c,by simpa⟩).mp (congrArg Prod.fst h)

theorem cases_lap (_a : 0≤s) (l : s<2*period q) :
    s<period q ∨ ∃ u, 0≤u ∧ u<period q ∧ s=u+period q := by
  rcases lt_or_ge s (period q) with h|h
  · exact .inl h
  · exact .inr ⟨s-period q,by linarith,by linarith,by ring⟩

theorem simple (b : Bool) (a : 0≤s) (l : s<2*period (2*k+1)) (c : 0≤t)
    (r : t<2*period (2*k+1)) (h : track (2*k+1) b s=track (2*k+1) b t) : s=t := by
  rcases cases_lap a l with m|⟨x,p,u,rfl⟩ <;> rcases cases_lap c r with n|⟨y,f,v,rfl⟩
  · exact one_lap b a m c n h
  · exact (apart a m f v b h).elim
  · exact (apart c n p u b h.symm).elim
  · rw [change_lane p u.le,change_lane f v.le] at h
    have eq : (↑x : Lon (2*k+1))=↑y := (Prod.mk.inj h).1
    obtain rfl := (AddCircle.coe_eq_coe_iff_of_mem_Ico (a:=0)
      ⟨p,by simpa⟩ ⟨f,by simpa⟩).mp eq
    rfl

end
end HardPetal.Torus
