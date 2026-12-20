import RibbonJoin

namespace HardPetal.Tour
open PetalProjection PetalProjection.Ribbon Surface Set
noncomputable section
variable {m : ℕ}

abbrev Span (m : ℕ) := Σ _ : Dart m × Bool, UnitSeg
def unit (d : Dart m) (i : Bool) (r : UnitSeg) : Span m := ⟨(d,i),r⟩

def visit (d : Dart m) := if d.firstPass then d.label.val else m+d.label.val
def period (m : ℕ) : ℝ := 4*(2*(m:ℝ))

theorem visit_lt (d : Dart m) : visit d<2*m := by
  have := d.label.isLt
  rw [visit]
  split <;> omega

theorem visit_inj {d e : Dart m} (v : visit d=visit e) (o : d.outgoing=e.outgoing) :
    d=e := by
  obtain ⟨⟨i,hi⟩,a,b⟩ := d
  obtain ⟨⟨j,hj⟩,c,f⟩ := e
  change b=f at o
  subst f
  cases a <;> cases c <;> simp [visit] at v ⊢ <;> omega

theorem source_out (d : Dart m) : (sourceDart d).outgoing=true := by
  rw [sourceDart]
  split
  · assumption
  · rename_i k; simp [outgoing,k]

theorem next {d : Dart m} (o : d.outgoing=true) :
    visit (edgeMate d) = visit d + 1 ∨
      visit d+1=2*m ∧ visit (edgeMate d)=0 := by
  obtain ⟨⟨i,h⟩,f,b⟩ := d
  change b=true at o
  subst b
  cases f <;> by_cases k : i+1<m <;> simp [visit,edgeMate,k] <;> omega

def delay (i : Bool) (r : UnitSeg) : ℝ := (if i then 1 else 0)+r.val

def phase (d : Dart m) (i : Bool) (r : UnitSeg) :=
  if d.outgoing then delay i r else 4-delay i r

def tick (d : Dart m) (i : Bool) (r : UnitSeg) : ℝ :=
  4*(visit (sourceDart d) : ℝ)+phase d i r

def time (u : Span m) : AddCircle (period m) := (tick u.1.1 u.1.2 u.2 : ℝ)

theorem atCross (d : Dart m) :
    time (unit d false start) = ((4*(visit d : ℝ) : ℝ) : AddCircle (period m)) := by
  change ((tick d false start : ℝ) : AddCircle (period m))=_
  by_cases h : d.outgoing=true
  · simp [tick,sourceDart,phase,delay,start,h]
  have k := next (d:=edgeMate d) (by simp [outgoing,h])
  rw [mateTwice] at k
  rcases k with e|⟨e,z⟩
  · have a : (visit d : ℝ)=visit (edgeMate d)+1 := by exact_mod_cast e
    have t : tick d false start = 4*(visit d:ℝ) := by
      simp [tick,phase,sourceDart,delay,start,h,a]
      ring
    rw [t]
  · have a : (visit (edgeMate d) : ℝ)+1=2*(m:ℝ) := by exact_mod_cast e
    have t : tick d false start=period m := by
      simp [tick,phase,sourceDart,delay,start,h,period]
      linarith
    rw [t,z]
    simp

theorem atPort (d : Dart m) : time (unit d false stop)=time (unit d true start) := by
  simp [time,unit,tick,phase,delay,start,stop]

theorem atMid (d : Dart m) :
    time (unit d true stop) = ((4*(visit (sourceDart d):ℝ)+2 : ℝ) : AddCircle (period m)) := by
  have e : phase d true stop=2 := by
    cases h : d.outgoing <;> norm_num [phase,delay,stop,h]
  simp [time,unit,tick,e]

theorem clockCont : Continuous (time (m:=m)) := by
  apply continuous_sigma_iff.mpr
  rintro ⟨d,i⟩
  apply (AddCircle.continuous_mk' (period m)).comp
  change Continuous fun x : UnitSeg => tick d i x
  rw [show (fun x => tick d i x) = (fun x => 4*(visit (sourceDart d):ℝ)+phase d i x) from rfl]
  cases h : d.outgoing <;> simp only [phase,delay,h,Bool.false_eq_true,↓reduceIte] <;> fun_prop

end
end HardPetal.Tour
