import StrandOthers

namespace HardPetal.Strand
open AmbientTriangle Vertical Warp Set
noncomputable section
variable {N D i j k : ℕ} {A B : Set V}

variable (g : Web N D)
namespace Web

open Loom (strip zone before untilRow gap_len before_next slot rooms inter phase slots_disjoint inter_disjoint separate enter exit)
open Loom (depth ramp_down ramp_up trough bar_inside)

def tight (i : ℕ) :=
  if g.fromLane i=g.toLane i then zone i (g.fromLane i)
  else bar (g.fromLane i) (g.toLane i) (tick i) 1

def trimmed := (⋃ i∈Iio N, g.tight i) ∪ (parallels N D ∪ g.waiting) ∪ closing N D

def erase (x y : ℝ) := ∃ i<N, rooms i y ∧ g.silent i ∧ x=g.fromLane i
def flatten (x y z f : ℝ) :=
  ((¬g.erase x y ∨ 1<z) ∧ z=f) ∨
  (∃ i<N, rooms i y ∧ g.silent i ∧ x=g.fromLane i ∧ z=depth (tick i) y ∧ z<1 ∧ f=1)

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
    (k : g.silent i → x≠g.fromLane i) (z : ℝ) : g.flatten x y z z := by
  refine .inl ⟨.inl ?_,rfl⟩
  rintro ⟨j,_,r,s,e⟩
  obtain rfl := slots_disjoint m (show slot j y from ⟨r.1.le,r.2.le⟩)
  exact k s e

theorem flatten_under (h : i<N) (p : j∈Ioo i (i+D)) :
    Wires .Z g.flatten (g.under i j) (g.under i j) := by
  apply Wires.Z
  intro r l u
  have a : tick i-1≤tick i+1 := by linarith
  apply g.hold h ⟨lo a l,hi a u⟩
  intro s
  have m : g.c j∈g.others i := g.other_at.mpr ⟨j,p.1,p.2,rfl⟩
  rw [pos,pos,←g.silent_eq h s m,stay]
  have v : g.c j∈g.active i := g.member p.1.le p.2
  rcases (g.different h m).1.lt_or_gt with t|t
  · exact (g.rank_strict (g.member (i:=i) le_rfl (by have := g.count;omega)) t).ne'
  exact (g.rank_strict v t).ne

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

theorem flatten_move {i : ℕ} (h : i<N) (s : g.silent i) {y z : ℝ}
    (l : slot i y) (k : z=depth (tick i) y) : g.flatten (g.fromLane i) y z 1 := by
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

theorem flatten_one {i : ℕ} (h : i<N) :
    Wires .Z g.flatten (bar (g.fromLane i) (g.toLane i) (tick i) 1) (g.tight i) := by
  rw [tight]
  split
  · next e =>
    rw [←e,zone,bar]
    rw [divide (g.fromLane i) 1 (b:=tick i+1/2) (by linarith) (by linarith),
      divide (g.fromLane i) 1 (b:=tick i-1/2) (by linarith) (by linarith)]
    repeat' apply Wires.join
    all_goals
      apply Wires.Z
      intro r l u
      simp only [stay]
      apply g.flatten_move h e
      · unfold slot blend; constructor <;> linarith
    · rw [ramp_down (by unfold blend;linarith) (by unfold blend;linarith)]
      unfold blend;ring
    · rw [trough (by unfold blend;linarith) (by unfold blend;linarith)]
    · rw [ramp_up (by unfold blend;linarith) (by unfold blend;linarith)]
      unfold blend;ring
  · next e =>
    have p : Poly (bar (g.fromLane i) (g.toLane i) (tick i) 1) :=
      .join (.join (.line ..) (.line ..)) (.line ..)
    apply p.fixed
    intro x y z k
    exact g.hold h (bar_inside k) (fun s => (e s).elim) z

theorem trim : Iso g.sorted g.trimmed := by
  apply Wires.iso _ g.flatten_safe (d:=.Z)
  unfold sorted trimmed normalized waiting parallels closing
  refine ((Wires.finite (Set.finite_Iio _) (fun _ h => g.flatten_one h)).join
    ((Wires.finite (Set.finite_Iic _) (fun _ h =>
      Wires.finite (Set.finite_Iio D) (fun j _ => g.flatten_gap h j))).join
    (Wires.finite (Set.finite_Iio N) (fun i h => Wires.finite (Set.finite_Ioo i (i+D)) (fun _ l => g.flatten_under h l))))).join
    (Wires.finite (Set.finite_Iio D) (fun j _ => g.flatten_end j))

theorem tighten : Iso g.raw g.trimmed :=
  ((g.wrap.trans g.slant).trans g.sort).trans g.trim


end Web

end
end HardPetal.Strand
