import RibbonTrace

namespace HardPetal.Tour
open PetalProjection PetalProjection.Ribbon Surface Set
noncomputable section
variable {S : Type*} [TopologicalSpace S] {m : ℕ} {v o : Fin m → Bool}
variable (p : Surface.Atlas (vertexTurn v o) S) (h : Heights o)

theorem normal (d : Dart m) (i : Bool) (r : UnitSeg) :
    ∃ e j s, phase e j s<4 ∧ stamp p h (unit d i r)=stamp p h (unit e j s) := by
  rcases (limit d i r).2.eq_or_lt with g|g
  · have u := r.property.1
    have w := r.property.2
    have a : d.outgoing=false ∧ i=false ∧ r.val=0 := by
      unfold phase delay at g
      split at g <;> split at g <;> grind
    obtain ⟨z,rfl,k⟩ := a
    obtain rfl := (show r=start from Subtype.ext k)
    exact ⟨_,_,_,by norm_num [phase,z,delay,start],stampedCross p h d⟩
  · exact ⟨_,_,_,g,rfl⟩

theorem delay_inj (d : Dart m) {i j : Bool} {r s : UnitSeg} (e : delay i r=delay j s) :
    stamp p h (unit d i r)=stamp p h (unit d j s) := by
  have a := r.property.1
  have b := r.property.2
  have c := s.property.1
  have f := s.property.2
  cases i <;> cases j <;> simp [delay] at e
  · rw [show r=s from Subtype.ext e]
  · rw [show r=stop from Subtype.ext (show r.val=1 by linarith),
      show s=start from Subtype.ext (show s.val=0 by linarith)]
    exact stampedPort p h _
  · rw [show s=stop from Subtype.ext (show s.val=1 by linarith),
      show r=start from Subtype.ext (show r.val=0 by linarith)]
    exact (stampedPort p h _).symm
  · rw [show r=s from Subtype.ext e]

theorem two {i j : Bool} {r s : UnitSeg} (e : delay i r=4-delay j s) :
    i=true ∧ j=true ∧ r=stop ∧ s=stop := by
  have a := r.property.2
  have b := s.property.2
  cases i <;> cases j <;> simp [delay] at e ⊢ <;> try linarith
  exact ⟨Subtype.ext (show r.val=1 by linarith),Subtype.ext (show s.val=1 by linarith)⟩

theorem phase_inj {d e : Dart m} {i j : Bool} {r s : UnitSeg}
    (a : sourceDart d=sourceDart e) (b : phase d i r=phase e j s) :
    stamp p h (unit d i r)=stamp p h (unit e j s) := by
  cases k : d.outgoing <;> cases l : e.outgoing <;>
    simp [sourceDart,phase,k,l] at a b
  · have z := congrArg edgeMate a
    rw [mateTwice,mateTwice] at z
    subst e
    exact delay_inj p h _ b
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := two (i:=j) (r:=s) (j:=i) (s:=r) b.symm
    rw [←a]; exact stampedMid p h _
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := two b
    rw [a]; exact (stampedMid p h _).symm
  · subst e; exact delay_inj p h _ b

theorem tick_inj {d e : Dart m} {i j : Bool} {r s : UnitSeg}
    (a : phase d i r<4) (b : phase e j s<4) (t : time (unit d i r)=time (unit e j s)) :
    stamp p h (unit d i r)=stamp p h (unit e j s) := by
  let _ : Fact (0<period m) := ⟨period_pos (Nat.zero_lt_of_lt d.label.isLt)⟩
  have eq := (AddCircle.coe_eq_coe_iff_of_mem_Ico (before a) (before b)).mp t
  have l := (limit d i r).1
  have u := (limit e j s).1
  unfold tick at eq
  have visitEq : visit (sourceDart d)=visit (sourceDart e) := by
    rcases lt_trichotomy (visit (sourceDart d)) (visit (sourceDart e)) with v|v|v
    · have : (visit (sourceDart d):ℝ)+1≤visit (sourceDart e) := by exact_mod_cast v
      linarith
    · exact v
    · have : (visit (sourceDart e):ℝ)+1≤visit (sourceDart d) := by exact_mod_cast v
      linarith
  rw [visitEq] at eq
  exact phase_inj p h (visit_inj visitEq ((source_out d).trans (source_out e).symm))
    (add_left_cancel eq)

end
end HardPetal.Tour
