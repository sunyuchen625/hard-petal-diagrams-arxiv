import WarpRank

namespace HardPetal.Warp
open AmbientTriangle Vertical Set
noncomputable section

variable {N : ℕ} (g : Loom N)
namespace Loom

def normalized := ⋃ i∈Iio N, bar (g.here i) (g.other (i+1)) (tick i) 1
def under (i : ℕ) := arc (g.other i,tick i-1,1) (g.here (i+1),tick i+1,1)
def waiting := ⋃ i∈Iio N, g.under i
def parallels (N : ℕ) := ⋃ i∈Iic N, strip N i 0 ∪ strip N i 2
def closing (N : ℕ) := Gate.bridge 0 (-4) (tick N) ∪ Gate.bridge 2 (-4) (tick N)
def sorted := g.normalized ∪ (parallels N ∪ g.waiting) ∪ closing N

theorem under_wire {i : ℕ} (h : i<N) : Wires .X g.sorting (zone i (g.c (i+1))) (g.under i) := by
  apply Wires.X
  intro r l u
  rw [stay,stay]
  refine ⟨by simp,fun _ => ?_,by simp⟩
  rcases l.eq_or_lt with e|l
  · subst r
    simp only [blend,sub_zero,one_mul,zero_mul,add_zero]
    exact .inl ⟨i,h.le,enter h,.inr ⟨rfl,rfl⟩⟩
  rcases u.eq_or_lt with e|u
  · subst r
    simp only [blend,sub_self,zero_mul,one_mul,zero_add]
    exact .inl ⟨i+1,Nat.succ_le_of_lt h,exit h,.inl ⟨rfl,rfl⟩⟩
  · refine .inr ⟨i,h,?_,rfl,?_⟩
    · unfold rooms blend
      constructor <;> linarith
    · congr 1; unfold blend; ring

theorem gap_wire {i : ℕ} (h : i≤N) :
    Wires .X g.sorting (strip N i (g.c i) ∪ strip N i (g.c (i+1)))
      (strip N i 0 ∪ strip N i 2) := by
  have aux (x v : ℝ) (p : g.positions i x v) :
      Wires .X g.sorting (strip N i x) (strip N i v) := by
    apply Wires.X
    intro r l u
    simp only [stay]
    exact ⟨by simp,fun _ => .inl ⟨i,h,⟨lo (gap_len h).le l,hi (gap_len h).le u⟩,p⟩,by simp⟩
  have w := (aux _ _ (.inl ⟨rfl,rfl⟩)).join (aux _ _ (.inr ⟨rfl,rfl⟩))
  rcases g.ordered h with ⟨a,b⟩|⟨a,b⟩
  · rwa [a,b] at w
  · rwa [a,b,union_comm (strip N i 2)] at w

theorem end_wire : Wires .X g.sorting g.ends (closing N) := by
  have aux (x v : ℝ) (p : g.positions 0 x v) :
      Wires .X g.sorting (Gate.bridge x (-4) (tick N)) (Gate.bridge v (-4) (tick N)) := by
    unfold Gate.bridge
    repeat' apply Wires.join
    all_goals apply Wires.X;intro r l u;simp only [stay]
    · exact ⟨fun e => by unfold blend at e; linarith,fun _ => (g.cut p).1,fun _ => p⟩
    · exact ⟨by norm_num,by norm_num,fun _ => p⟩
    · exact ⟨fun e => by unfold blend at e; linarith,fun _ => (g.cut p).2,fun _ => p⟩
  have w := (aux _ _ (.inl ⟨rfl,rfl⟩)).join (aux _ _ (.inr ⟨rfl,rfl⟩))
  unfold ends closing
  rcases g.ordered (Nat.zero_le _) with ⟨a,b⟩|⟨a,b⟩
  · rwa [a,b] at w
  · rwa [a,b,union_comm (Gate.bridge 2 _ _)] at w


theorem sort_left {i : ℕ} (h : i<N) {y z : ℝ}
    (w : tick i-1≤y) (e : y≤tick i-1/2) (u : z≤1) (k : z=1 → y=tick i-1) :
    g.sorting y z (g.c i) (g.here i) := by
  refine ⟨fun _ => ⟨i,h,⟨w,by linarith⟩,?_⟩,fun t => ?_,fun t => (u.not_gt t).elim⟩
  · have a : phase (tick i) y=0 := max_eq_left ((min_le_right _ _).trans (by linarith))
    rw [a]; simp [blend]
  · rw [k t]; exact .inl ⟨i,h.le,enter h,.inl ⟨rfl,rfl⟩⟩

theorem sort_right {i : ℕ} (h : i<N) {y z : ℝ}
    (w : tick i+1/2≤y) (e : y≤tick i+1) (u : z≤1) (k : z=1 → y=tick i+1) :
    g.sorting y z (g.c (i+2)) (g.other (i+1)) := by
  refine ⟨fun _ => ⟨i,h,⟨by linarith,e⟩,?_⟩,fun t => ?_,fun t => (u.not_gt t).elim⟩
  · have a : phase (tick i) y=1 := by
      rw [phase,min_eq_left (by linarith),max_eq_right zero_le_one]
    rw [a]; simp [blend]
  · rw [k t]; exact .inl ⟨i+1,Nat.succ_le_of_lt h,exit h,.inr ⟨rfl,rfl⟩⟩

theorem bar_wire {i : ℕ} (h : i<N) :
    Wires .X g.sorting (bar (g.c i) (g.c (i+2)) (tick i) 1)
      (bar (g.here i) (g.other (i+1)) (tick i) 1) := by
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
      (Wires.finite (Set.finite_Iio _) (fun _ h => g.under_wire h)))).join g.end_wire

end Loom

end
end HardPetal.Warp
