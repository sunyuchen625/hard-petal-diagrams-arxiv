import StrandSorting

namespace HardPetal.Strand
open AmbientTriangle Vertical Warp Set
noncomputable section
variable {N D i j k : ℕ} {A B : Set V}

variable (g : Web N D)
namespace Web

open Loom (strip zone before untilRow gap_len before_next slot rooms inter phase slots_disjoint inter_disjoint separate enter exit)

def normalized := ⋃ i∈Iio N, bar (g.fromLane i) (g.toLane i) (tick i) 1
def under (i j : ℕ) := arc (g.pos i j,tick i-1,1) (g.pos (i+1) j,tick i+1,1)
def waiting := ⋃ i∈Iio N, ⋃ j∈Ioo i (i+D), g.under i j
def parallels (N D : ℕ) := ⋃ i∈Iic N, ⋃ j∈Iio D, strip N i j
def closing (N D : ℕ) := ⋃ j∈Iio D, Gate.bridge j (-4) (tick N)
def sorted := g.normalized ∪ (parallels N D ∪ g.waiting) ∪ closing N D

theorem reindex (h : i≤N) (F : ℝ → Set V) :
    (⋃ j∈Ico i (i+D), F (g.pos i j))=⋃ k∈Iio D, F k := by
  ext p
  simp only [mem_iUnion,mem_Ico,mem_Iio]
  constructor
  · rintro ⟨j,⟨a,b⟩,t⟩
    refine ⟨order (g.active i) (g.c j),?_,t⟩
    exact (small (g.member a b)).trans_eq (g.card h)
  rintro ⟨j,a,t⟩
  have u := Finset.mem_range.mpr a
  rw [←g.order_range h] at u
  obtain ⟨x,p,e⟩ := Finset.mem_image.mp u
  obtain ⟨k,l,b,rfl⟩ := g.active_at.mp p
  exact ⟨k,⟨l,b⟩,by rw [pos,rank,e];exact t⟩

theorem under_wire (h : i<N) (k : j∈Ioo i (i+D)) :
    Wires .X g.sorting (zone i (g.c j)) (g.under i j) := by
  obtain ⟨p,q⟩ := k
  have a := g.member p.le q
  have b := g.member (i:=i+1) (j:=j) (by omega) (by omega)
  apply Wires.X
  intro r l u
  rw [stay,stay]
  refine ⟨by simp,fun _ => ?_,by simp⟩
  rcases l.eq_or_lt with e|l
  · subst r
    simp only [blend,sub_zero,one_mul,zero_mul,add_zero]
    exact .inl ⟨i,h.le,enter h,a,rfl⟩
  rcases u.eq_or_lt with e|u
  · subst r
    simp only [blend,sub_self,zero_mul,one_mul,zero_add]
    exact .inl ⟨i+1,Nat.succ_le_of_lt h,exit h,b,rfl⟩
  refine .inr ⟨i,h,?_,a,b,?_⟩
  · unfold rooms blend;constructor <;> linarith
  unfold pos;congr 1;unfold blend;ring

theorem gap_wire (h : i≤N) :
    Wires .X g.sorting (⋃ j∈Ico i (i+D), strip N i (g.c j))
      (⋃ k∈Iio D, strip N i k) := by
  rw [←g.reindex h (strip N i)]
  apply Wires.finite (Set.finite_Ico ..)
  rintro j ⟨a,b⟩
  apply Wires.X
  intro r l u
  simp only [stay]
  exact ⟨by simp,fun _ => .inl ⟨i,h,⟨lo (gap_len h).le l,hi (gap_len h).le u⟩,g.member a b,rfl⟩,by simp⟩

theorem end_wire : Wires .X g.sorting g.ends (closing N D) := by
  have aux (x v : ℝ) (p : g.positions 0 x v) :
      Wires .X g.sorting (Gate.bridge x (-4) (tick N)) (Gate.bridge v (-4) (tick N)) := by
    unfold Gate.bridge
    repeat' apply Wires.join
    all_goals apply Wires.X;intro r l u;simp only [stay]
    · exact ⟨fun e => by unfold blend at e; linarith,fun _ => (g.cut p).1,fun _ => p⟩
    · exact ⟨by norm_num,by norm_num,fun _ => p⟩
    · exact ⟨fun e => by unfold blend at e; linarith,fun _ => (g.cut p).2,fun _ => p⟩
  have f := g.reindex (Nat.zero_le N) (fun x => Gate.bridge x (-4) (tick N))
  simp only [zero_add,show Ico 0 D=Iio D by ext;simp] at f
  rw [closing,←f]
  exact Wires.finite (Set.finite_Iio _) (fun j h => aux _ _ ⟨g.member (Nat.zero_le _)
    (by simpa using h),rfl⟩)

theorem sort_left {i : ℕ} (h : i<N) {y z : ℝ}
    (w : tick i-1≤y) (e : y≤tick i-1/2) (u : z≤1) (k : z=1 → y=tick i-1) :
    g.sorting y z (g.c i) (g.fromLane i) := by
  refine ⟨fun _ => ⟨i,h,⟨w,by linarith⟩,?_⟩,fun t => ?_,fun t => (u.not_gt t).elim⟩
  · have a : phase (tick i) y=0 := max_eq_left ((min_le_right _ _).trans (by linarith))
    rw [a]; simp [blend]
  · rw [k t]; exact .inl ⟨i,h.le,enter h,g.member le_rfl (by have := g.count;omega),rfl⟩

theorem sort_right {i : ℕ} (h : i<N) {y z : ℝ}
    (w : tick i+1/2≤y) (e : y≤tick i+1) (u : z≤1) (k : z=1 → y=tick i+1) :
    g.sorting y z (g.c (i+D)) (g.toLane i) := by
  refine ⟨fun _ => ⟨i,h,⟨by linarith,e⟩,?_⟩,fun t => ?_,fun t => (u.not_gt t).elim⟩
  · have a : phase (tick i) y=1 := by
      rw [phase,min_eq_left (by linarith),max_eq_right zero_le_one]
    rw [a]; simp [blend]
  · rw [k t]; exact .inl ⟨i+1,Nat.succ_le_of_lt h,exit h,g.member (by have := g.count;omega) (by omega),rfl⟩

theorem bar_wire {i : ℕ} (h : i<N) :
    Wires .X g.sorting (bar (g.c i) (g.c (i+D)) (tick i) 1)
      (bar (g.fromLane i) (g.toLane i) (tick i) 1) := by
  unfold bar
  repeat' apply Wires.join
  all_goals apply Wires.X; intro r l u; simp only [stay]
  · apply g.sort_left h <;> unfold blend <;> (try intro) <;> linarith
  · refine ⟨fun _ => ⟨i,h,?_,?_⟩,by simp,by simp⟩
    · unfold slot blend; constructor <;> linarith
    · have a : phase (tick i) (blend r (tick i-1/2) (tick i+1/2))=r := by
        rw [phase,show blend r (tick i-1/2) (tick i+1/2)-tick i+1/2=r by unfold blend;ring,
            min_eq_right u,max_eq_right l]
      rw [a]
      exact ⟨rfl,rfl⟩
  · apply g.sort_right h <;> unfold blend <;> (try intro) <;> linarith

theorem sort : Iso (g.threaded 1) g.sorted := by
  rw [threaded,g.rails_eq]
  apply Wires.iso _ g.sorting_safe (d:=.X)
  refine ((Wires.finite (Set.finite_Iio _) (fun _ h => g.bar_wire h)).join
    ((Wires.finite (Set.finite_Iic _) (fun _ h => g.gap_wire h)).join
      (Wires.finite (Set.finite_Iio _) (fun _ h => Wires.finite (Set.finite_Ioo ..) (fun _ k => g.under_wire h k))))).join g.end_wire


end Web

end
end HardPetal.Strand
