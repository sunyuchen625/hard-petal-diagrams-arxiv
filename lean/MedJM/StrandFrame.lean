import StrandClosure
import GridConclusions
import WarpLetter

namespace HardPetal.Strand
open AmbientTriangle Vertical Warp Set
noncomputable section
variable {N D i j k : ℕ} {A B : Set V}

open Grid Chords
def past (N D i : ℕ) := (i+(N-D))%N

variable {b : Bool} {m : ℕ}

theorem earlier (h : D<N) (u : i<N) :
    past N D i=if i<D then N+i-D else i-D := by
  unfold past
  split
  · rw [Nat.mod_eq_of_lt (by omega)];omega
  · rw [Nat.mod_eq_sub_mod (by omega : N≤ i+(N-D)),Nat.mod_eq_of_lt (by omega)]
    omega

theorem past_eq : past N D i=past N D j ↔ i%N=j%N :=
  ⟨fun h => Nat.ModEq.add_right_cancel (Nat.ModEq.refl (N-D)) h,
    fun h => Nat.ModEq.add h (Nat.ModEq.refl (N-D))⟩

theorem past_step (h : D<N) : past N D (i+D)=i%N := by
  rw [past,show i+D+(N-D)=i+N by omega,Nat.add_mod_right]

theorem ahead (h : D<N) (u : i<N) : (past N D i+D)%N=i := by
  rw [past,Nat.mod_add_mod,show i+(N-D)+D=i+N by omega,Nat.add_mod_right,Nat.mod_eq_of_lt u]

theorem index_eq (u : i<N+D) (v : j<N+D) (h : D<N) :
    (i%N=j%N ↔ i=j ∨ i+N=j ∨ j+N=i) := by
  have e (k : ℕ) (a : k<N+D) : k%N=if k<N then k else k-N := by
    split
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [Nat.mod_eq_sub_mod (by omega : N≤k), Nat.mod_eq_of_lt (by omega)]
  rw [e i u,e j v]
  split <;> split <;> omega

theorem past_perm (h : D<N) :
    ((List.range N).map (past N D)).Perm (List.range N) := by
  have t : ((List.range N).map (past N D)).Nodup := by
    apply List.Nodup.map_on _ List.nodup_range
    intro i hi j hj l
    rw [List.mem_range] at hi hj
    rw [past_eq,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at l
    exact l
  apply (List.perm_ext_iff_of_nodup t List.nodup_range).mpr
  intro a
  simp only [List.mem_map,List.mem_range]
  constructor
  · rintro ⟨i,_,rfl⟩
    exact Nat.mod_lt _ (by omega)
  · intro t
    refine ⟨(a+D)%N,Nat.mod_lt _ (by omega),?_⟩
    rw [past,Nat.mod_add_mod]
    exact (past_step h).trans (Nat.mod_eq_of_lt t)

def frame (l : Shape N D m b) : Web N D where
  count := l.strands
  less := l.bounds.2.2.1
  c i := (Grid.row (stride N D) (past N D i) : ℝ)
  same i j a t := by
    have h := l.bounds.2.2.1
    simp only [Nat.cast_inj]
    rw [l.row_eq (show past N D i<N from Nat.mod_lt _ (by omega)),
      l.row_eq (show past N D j<N from Nat.mod_lt _ (by omega)),←index_eq a t h,←past_eq (i:=i) (j:=j)]
    constructor
    · intro e
      have k := Nat.ModEq.cancel_left_of_coprime l.coprime.2.symm e
      unfold Nat.ModEq at k
      rwa [Nat.mod_eq_of_lt (show past N D i<N from Nat.mod_lt _ (by omega)),
        Nat.mod_eq_of_lt (show past N D j<N from Nat.mod_lt _ (by omega))] at k
    · intro e;rw [e]

end
end HardPetal.Strand
