import DrawingFigureTiles

namespace HardPetal.Drawing
open AmbientTriangle Vertical Warp Set

namespace Four
open FigureEight
noncomputable section
variable {x y z w t : ℝ} {b : Bool}

def centre (b : Bool) : ℝ := if b then 1/2 else 3/2

def sense (b : Bool) : ℝ := if b then 1 else -1

def clip (u : ℝ) : ℝ := max (-1/2) (min (1/2) u)

def front (b : Bool) (u : ℝ) := centre b - sense b * clip u

def back (b : Bool) (u : ℝ) := centre b + sense b * (u/2)

def depth (u : ℝ) : ℝ := max 0 (max (-2*u-1) (2*u-1))

theorem under_set :
    (x,y,z)∈under t b ↔ -1≤y-t ∧ y-t≤1 ∧ x=back b (y-t) ∧ z=1 := by
  rw [under,interp]
  simp only [Prod.mk.injEq,stay]
  constructor
  · rintro ⟨r,p,q,rfl,rfl,rfl⟩
    unfold blend
    refine ⟨by linarith,by linarith,?_,rfl⟩
    cases b <;> simp only [back,centre,sense,ite_true,Bool.false_eq_true,ite_false] <;> ring
  rintro ⟨p,q,rfl,rfl⟩
  refine ⟨(y-t+1)/2,by linarith,by linarith,?_,by unfold blend;ring,rfl⟩
  cases b <;> simp [back,centre,sense,blend] <;> ring

theorem first_part (u : ℝ) (h : u≤ -1/2) : clip u= -1/2 ∧ depth u= -2*u-1 := by
  simp only [depth,clip,min_eq_right (show u≤1/2 by linarith),max_eq_left h,
    max_eq_left (show 2*u-1≤ -2*u-1 by linarith),
    max_eq_right (show 0≤ -2*u-1 by linarith),and_self]

theorem middle_part (u : ℝ) (h : -1/2≤u) (l : u≤1/2) : clip u=u ∧ depth u=0 := by
  unfold depth clip
  rw [min_eq_right l,max_eq_right h,max_eq_left (max_le (by linarith) (by linarith))]
  exact ⟨rfl,rfl⟩

theorem last_part (u : ℝ) (h : 1/2≤u) : clip u=1/2 ∧ depth u=2*u-1 := by
  unfold depth clip
  rw [min_eq_left h,max_eq_right (show (-1:ℝ)/2≤1/2 by norm_num),
    max_eq_right (show -2*u-1≤2*u-1 by linarith),
    max_eq_right (show 0≤2*u-1 by linarith)]
  exact ⟨rfl,rfl⟩

theorem over_set :
    (x,y,z)∈over t b ↔ -1≤y-t ∧ y-t≤1 ∧ x=front b (y-t) ∧ z=depth (y-t) := by
  simp only [over,bar,mem_union,interp,stay,Prod.mk.injEq,front]
  constructor
  · rintro ((⟨r,p,q,rfl,rfl,rfl⟩|⟨r,p,q,rfl,rfl,rfl⟩)|⟨r,p,q,rfl,rfl,rfl⟩)
    · unfold blend
      refine ⟨by linarith,by linarith,?_,?_⟩
      · rw [(first_part _ (by linarith)).1]
        cases b <;> norm_num [centre,sense]
      rw [(first_part _ (by linarith)).2];ring
    · unfold blend
      refine ⟨by linarith,by linarith,?_,?_⟩
      · rw [(middle_part _ (by linarith) (by linarith)).1]
        cases b <;> simp [centre,sense] <;> ring
      rw [(middle_part _ (by linarith) (by linarith)).2]
    unfold blend
    refine ⟨by linarith,by linarith,?_,?_⟩
    · rw [(last_part _ (by linarith)).1]
      cases b <;> norm_num [centre,sense]
    rw [(last_part _ (by linarith)).2];ring
  rintro ⟨p,q,rfl,rfl⟩
  rcases le_total (y-t) (-1/2) with a|a
  · rw [(first_part _ a).1,(first_part _ a).2]
    refine .inl (.inl ⟨2*(y-t+1),by linarith,by linarith,?_,by unfold blend;ring,by unfold blend;ring⟩)
    cases b <;> norm_num [centre,sense]
  rcases le_total (y-t) (1/2) with c|c
  · rw [(middle_part _ a c).1,(middle_part _ a c).2]
    refine .inl (.inr ⟨y-t+1/2,by linarith,by linarith,?_,by unfold blend;ring,rfl⟩)
    cases b <;> simp [centre,sense,blend] <;> ring
  rw [(last_part _ c).1,(last_part _ c).2]
  refine .inr ⟨2*(y-t)-1,by linarith,by linarith,?_,by unfold blend;ring,by unfold blend;ring⟩
  cases b <;> norm_num [centre,sense]

theorem on_axis (b : Bool) (u : ℝ) :
    (front b u=back b u ↔ u=0) ∧
    (u<0 → 0<sense b * (front b u-back b u)) ∧
    (0<u → sense b * (front b u-back b u)<0) := by
  have a : u<0 → clip u≤0 := by
    intro p;exact max_le (by norm_num) (min_le_of_right_le p.le)
  have c : 0<u → 0≤clip u := by
    intro p;exact le_max_of_le_right (le_min (by norm_num) p.le)
  have d : clip 0=0 := (middle_part _ (by norm_num) (by norm_num)).1
  cases b <;> simp only [front,back,sense,ite_true,Bool.false_eq_true,ite_false,one_mul,neg_mul] <;>
    refine ⟨⟨fun h => ?_,?_⟩,fun l => ?_,fun l => ?_⟩
  all_goals first
    | (rcases lt_trichotomy u 0 with l|e|l
       · linarith [a l]
       · exact e
       · linarith [c l])
    | (rintro rfl;rw [d];ring)
    | linarith [a l]
    | linarith [c l]

/-- The projection of the two moving strands has exactly one
intersection, at the stated depths. -/
theorem crossing :
    ((x,y,z)∈over t b ∧ (x,y,w)∈under t b) ↔
    y=t ∧ x=centre b ∧ z=0 ∧ w=1 := by
  rw [over_set,under_set]
  obtain ⟨a,c⟩ := middle_part 0 (by norm_num) (by norm_num)
  constructor
  · rintro ⟨⟨_,_,p,rfl⟩,_,_,q,rfl⟩
    have d := (on_axis b _).1.mp (p.symm.trans q)
    rw [d,front,a] at p
    exact ⟨by linarith,by simpa using p,by rw [d,c],rfl⟩
  rintro ⟨rfl,rfl,rfl,rfl⟩
  norm_num [front,back,a,c]

theorem sign {u : ℝ} (h : -1/2≤u) (k : u≤1/2) :
    front b u-back b u = -sense b * (3/2) * u := by
  rw [front,back,(middle_part _ h k).1]
  ring

theorem isolated (a : (x,y,w)∈third t b) :
    (x,y,z)∉over t b ∪ under t b := by
  rw [third,rail_set _ _ (by linarith)] at a
  obtain ⟨p,_,_,_⟩ := a
  have u : -1/2≤clip (y-t) := le_max_left _ _
  have v : clip (y-t)≤1/2 := max_le (by norm_num) (min_le_left _ _)
  rw [mem_union,over_set,under_set]
  rintro (⟨_,_,q,_⟩|⟨l,k,q,_⟩) <;> cases b <;>
    simp [front,back,centre,sense] at p q <;> linarith

end
end Four
end HardPetal.Drawing
