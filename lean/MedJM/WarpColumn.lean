import WarpClosure
import GridClosure

namespace HardPetal.Warp
open AmbientTriangle Vertical Set
noncomputable section

open Grid Chords
def past (N i : ℕ) := (i+(N-2))%N

variable {N m i j : ℕ} {b : Bool}

theorem earlier (h : 5≤N) (u : i<N) :
    past N i=if i<2 then N+i-2 else i-2 := by
  unfold past
  split
  · rw [Nat.mod_eq_of_lt (by omega)];omega
  · rw [Nat.mod_eq_sub_mod (by omega : N≤ i+(N-2)),Nat.mod_eq_of_lt (by omega)]
    omega

theorem past_eq : past N i=past N j ↔ i%N=j%N :=
  ⟨fun h => Nat.ModEq.add_right_cancel (Nat.ModEq.refl (N-2)) h,
    fun h => Nat.ModEq.add h (Nat.ModEq.refl (N-2))⟩

theorem past_two (h : 5≤N) : past N (i+2)=i%N := by
  rw [past,show i+2+(N-2)=i+N by omega,Nat.add_mod_right]

theorem ahead (h : 5≤N) (u : i<N) : (past N i+2)%N=i := by
  rw [past,Nat.mod_add_mod,show i+(N-2)+2=i+N by omega,Nat.add_mod_right,Nat.mod_eq_of_lt u]

theorem index_eq (u : i≤N+1) (v : j≤N+1) (h : 5≤N) :
    (i%N=j%N ↔ i=j ∨ i+N=j ∨ j+N=i) := by
  have e (k : ℕ) (a : k≤N+1) : k%N=if k<N then k else k-N := by
    split
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [Nat.mod_eq_sub_mod (by omega : N≤k), Nat.mod_eq_of_lt (by omega)]
  rw [e i u,e j v]
  split <;> split <;> omega

theorem past_perm (h : 5≤N) :
    ((List.range N).map (past N)).Perm (List.range N) := by
  have t : ((List.range N).map (past N)).Nodup := by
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
    refine ⟨(a+2)%N,Nat.mod_lt _ (by omega),?_⟩
    rw [past,Nat.mod_add_mod]
    exact (past_two h).trans (Nat.mod_eq_of_lt t)

structure Linear (N m : ℕ) (b : Bool) : Prop where
  big : 5≤N
  rule : Shape N 2 m b

namespace Linear

def frame (l : Linear N m b) : Loom N where
  big := l.big
  c i := (Grid.row (stride N 2) (past N i) : ℝ)
  same i j a t := by
    have h := l.big
    simp only [Nat.cast_inj]
    rw [l.rule.row_eq (show past N i<N from Nat.mod_lt _ (by omega)),
      l.rule.row_eq (show past N j<N from Nat.mod_lt _ (by omega)),←index_eq a t h,←past_eq (i:=i) (j:=j)]
    constructor
    · intro e
      have k := Nat.ModEq.cancel_left_of_coprime l.rule.coprime.2.symm e
      unfold Nat.ModEq at k
      rwa [Nat.mod_eq_of_lt (show past N i<N from Nat.mod_lt _ (by omega)),
        Nat.mod_eq_of_lt (show past N j<N from Nat.mod_lt _ (by omega))] at k
    · intro e;rw [e]

end Linear

end
end HardPetal.Warp
