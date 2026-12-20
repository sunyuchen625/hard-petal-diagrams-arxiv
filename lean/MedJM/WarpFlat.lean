import WarpSort

namespace HardPetal.Warp
open AmbientTriangle Vertical Set
noncomputable section

variable {N : ℕ} (g : Loom N)
namespace Loom

def silent (i : ℕ) := g.here i=g.other (i+1)

def stage (i : ℕ) :=
  if g.here i=g.other (i+1) then zone i (g.here i)
  else bar (g.here i) (g.other (i+1)) (tick i) 1

def trimmed := (⋃ i∈Iio N, g.stage i) ∪ (parallels N ∪ g.waiting) ∪ closing N

def erase (x y : ℝ) := ∃ i<N, rooms i y ∧ g.silent i ∧ x=g.here i
def depth (t y : ℝ) := max 0 (2*|y-t|-1)
def flatten (x y z f : ℝ) :=
  ((¬g.erase x y ∨ 1<z) ∧ z=f) ∨
  (∃ i<N, rooms i y ∧ g.silent i ∧ x=g.here i ∧ z=depth (tick i) y ∧ z<1 ∧ f=1)

theorem flatten_safe : Safe g.flatten := by
  intro x y u v w t p q
  rcases p with ⟨a,rfl⟩|⟨i,h,r,s,e,f,k,rfl⟩ <;>
    rcases q with ⟨a',rfl⟩|⟨j,l,r',s',e',f',k',rfl⟩
  · exact ⟨id,id⟩
  · have h := a.resolve_left (not_not.mpr ⟨j,l,r',s',e'⟩)
    constructor <;> intro <;> linarith
  · have h := a'.resolve_left (not_not.mpr ⟨i,h,r,s,e⟩)
    constructor <;> intro <;> linarith
  · obtain rfl := slots_disjoint (show slot i y from ⟨r.1.le,r.2.le⟩)
      (show slot j y from ⟨r'.1.le,r'.2.le⟩)
    simp [f,f']

theorem in_gap {j : ℕ} (h : j≤N) {y : ℝ} (m : inter N j y) (x z : ℝ) :
    g.flatten x y z z :=
  .inl ⟨.inl (by rintro ⟨i,a,r,_⟩;exact separate a h r m),rfl⟩

theorem hold {i : ℕ} (_h : i<N) {x y : ℝ} (m : slot i y)
    (k : g.silent i → x≠g.here i) (z : ℝ) : g.flatten x y z z := by
  refine .inl ⟨.inl ?_,rfl⟩
  rintro ⟨j,_,r,s,e⟩
  obtain rfl := slots_disjoint m (show slot j y from ⟨r.1.le,r.2.le⟩)
  exact k s e

theorem row_slot {i : ℕ} {y : ℝ} (h : i<N) (l : slot i y) :
    rooms i y ∨ inter N i y ∨ inter N (i+1) y := by
  obtain ⟨u,v⟩ := l
  rcases u.eq_or_lt with rfl|p
  · exact .inr (.inl (enter h))
  rcases v.eq_or_lt with rfl|q
  · exact .inr (.inr (exit h))
  exact .inl ⟨p,q⟩

theorem flatten_under {i : ℕ} (h : i<N) :
    Wires .Z g.flatten (g.under i) (g.under i) := by
  apply Wires.Z
  intro r l u
  have a : tick i-1≤tick i+1 := by linarith
  apply g.hold h ⟨lo a l,hi a u⟩
  intro s
  have e : g.here (i+1)=g.other i := by
    unfold silent at s
    rcases g.ordered h.le with ⟨_,_⟩|⟨_,_⟩ <;>
      rcases g.ordered (Nat.succ_le_of_lt h) with ⟨_,_⟩|⟨_,_⟩ <;> linarith
  rw [e,stay]
  rcases g.ordered h.le with ⟨_,_⟩|⟨_,_⟩ <;> linarith

theorem flatten_gap {i : ℕ} (h : i≤N) (x : ℝ) :
    Wires .Z g.flatten (strip N i x) (strip N i x) := by
  apply Wires.Z
  intro r l u
  exact g.in_gap h ⟨lo (gap_len h).le l,hi (gap_len h).le u⟩ _ _


theorem flatten_end (x : ℝ) :
    Wires .Z g.flatten (Gate.bridge x (-4) (tick N)) (Gate.bridge x (-4) (tick N)) := by
  have l : inter N 0 (-4) := ⟨le_refl (-4), (gap_len (Nat.zero_le N)).le⟩
  have t : untilRow N N=tick N := ite_eq_right (by omega)
  have u : inter N N (tick N) := by
    rw [←t]; exact ⟨(gap_len (le_refl N)).le,le_rfl⟩
  unfold Gate.bridge
  repeat' apply Wires.join
  all_goals apply Wires.Z; intro r a b; simp only [stay]
  · exact g.in_gap (Nat.zero_le _) l _ _
  · exact .inl ⟨.inr (by norm_num),rfl⟩
  · exact g.in_gap (le_refl N) u _ _

theorem ramp_down {t y : ℝ} (_l : t-1≤y) (h : y≤t-1/2) :
    depth t y=2*(t-y)-1 := by
  rw [depth,abs_of_nonpos (by linarith),max_eq_right (by linarith)]
  ring

theorem ramp_up {t y : ℝ} (l : t+1/2≤y) (_h : y≤t+1) :
    depth t y=2*(y-t)-1 := by
  rw [depth,abs_of_nonneg (by linarith),max_eq_right (by linarith)]

theorem trough {t y : ℝ} (l : t-1/2≤y) (h : y≤t+1/2) : depth t y=0 := by
  have k : |y-t|≤1/2 := abs_le.mpr ⟨by linarith,by linarith⟩
  rw [depth,max_eq_left (by linarith)]

theorem flatten_move {i : ℕ} (h : i<N) (s : g.silent i) {y z : ℝ}
    (l : slot i y) (k : z=depth (tick i) y) : g.flatten (g.here i) y z 1 := by
  obtain ⟨a,b⟩ := l
  rcases a.eq_or_lt with rfl|a
  · rw [k,ramp_down le_rfl (by linarith),show 2*(tick i-(tick i-1))-1=1 by ring]
    exact g.in_gap h.le (enter h) _ _
  rcases b.eq_or_lt with rfl|b
  · rw [k,ramp_up (by linarith) le_rfl,show 2*(tick i+1-tick i)-1=1 by ring]
    exact g.in_gap (Nat.succ_le_of_lt h) (exit h) _ _
  refine .inr ⟨i,h,⟨a,b⟩,s,rfl,k,?_,rfl⟩
  rw [k,depth,max_lt_iff]
  have := abs_lt.mpr (show -1<y-tick i ∧ y-tick i<1 by constructor <;> linarith)
  constructor <;> linarith

theorem bar_inside {a b x y z : ℝ} {i : ℕ} (h : (x,y,z)∈bar a b (tick i) 1) :
    slot i y := by
  simp only [bar,mem_union,interp,Prod.mk.injEq] at h
  rcases h with (⟨r,l,u,_,e,_⟩|⟨r,l,u,_,e,_⟩)|⟨r,l,u,_,e,_⟩ <;>
    unfold blend at e <;> unfold slot <;> constructor <;> linarith

end Loom

end
end HardPetal.Warp
