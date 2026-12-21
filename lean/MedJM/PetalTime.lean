import PetalCenter

namespace HardPetal.Petal
open AmbientTriangle Vertical Warp Set Board
noncomputable section

variable {n i j k : ℕ} {t r : ℝ} {y : Labels}

def portion (t : ℝ) := max 0 (min (t-1) 1)
def elapsed (r t : ℝ) := if t=0 then r else if t=1 then 3-r else t+1

theorem clock (h : 0≤t) (k : t≤3) :
    border (peak t) (portion t) ∧ elapsed (peak t) (portion t)=t := by
  rcases le_or_gt t 1 with m|m
  · rw [peak_left h m,portion,max_eq_left
      (le_trans (min_le_left ..) (by linarith : t-1≤0))]
    exact ⟨⟨h,m,le_rfl,zero_le_one,.inl rfl⟩,by simp [elapsed]⟩
  rcases le_or_gt 2 t with l|l
  · have e : peak t=3-t := by
      simpa only [show 3-(3-t)=t by ring] using peak_right (r:=3-t) (by linarith) (by linarith)
    rw [e,portion,min_eq_right (by linarith),max_eq_right zero_le_one]
    exact ⟨⟨by linarith,by linarith,zero_le_one,le_rfl,.inr (.inr rfl)⟩,by simp [elapsed]⟩
  have e : peak t=1 := by
    simpa only [show 1+(t-1)=t by ring] using peak_mid (r:=t-1) (by linarith) (by linarith)
  rw [e,portion,min_eq_left (by linarith),max_eq_right (by linarith)]
  exact ⟨⟨zero_le_one,le_rfl,by linarith,by linarith,.inr (.inl rfl)⟩,
    by rw [elapsed,ite_eq_right (by linarith),ite_eq_right (by linarith)];ring⟩

theorem timed (e : border r t) :
    ∃ w∈Icc (0:ℝ) 3, peak w=r ∧ portion w=t := by
  obtain ⟨k,l,a,b,h⟩ := e
  rcases h with rfl|rfl|rfl
  · refine ⟨r,⟨k,by linarith⟩,peak_left k l,?_⟩
    exact max_eq_left (le_trans (min_le_left ..) (by linarith : r-1≤0))
  · refine ⟨1+t,⟨by linarith,by linarith⟩,peak_mid a b,?_⟩
    rw [portion,show 1+t-1=t by ring,min_eq_left b,max_eq_right a]
  exact ⟨3-r,⟨by linarith,by linarith⟩,peak_right k l,
    by rw [portion,min_eq_right (by linarith),max_eq_right zero_le_one]⟩

abbrev Period := Icc (0:ℝ) 3
def visit (n : ℕ) (y : Labels) (i : ℕ) (u : Period) : V :=
  let z := ray n i (peak u) (portion u)
  (z.2+n, blend (portion u) (y i) (y (i+1)), z.1)

theorem times (n : ℕ) (y : Labels) (i : ℕ) (u : Period) :
    proj n (visit n y i u)=ray n i (peak u) (portion u) := by simp [proj,visit]

theorem visit_range (n : ℕ) (y : Labels) (i : ℕ) :
    Set.range (visit n y i)=petal n y i := by
  ext p
  rw [on_petal]
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨_,_,(clock u.2.1 u.2.2).1,times ..,rfl⟩
  rintro ⟨r,t,b,g,h⟩
  obtain ⟨u,e,rfl,rfl⟩ := timed b
  refine ⟨⟨u,e⟩,?_⟩
  obtain ⟨x,w,z⟩ := p
  rw [visit]
  dsimp only [proj] at *;rw [←g];simp [h]

end
end HardPetal.Petal
