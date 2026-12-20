import WarpRoute

namespace HardPetal.Warp
open AmbientTriangle Vertical Set
noncomputable section

variable {N : ℕ} (g : Loom N)
namespace Loom

def signed (i : ℕ) : Option Bool :=
  if g.here i=g.other (i+1) then none else some (decide (g.here i=2))

def event (i : ℕ) : Option (ℝ × Bool) := (g.signed i).map (Prod.mk (tick i))

def list (i : ℕ) := (List.range' i (N-i)).filterMap g.event

def sound (i : ℕ) :=
  match g.signed i with
  | none => gap (tick i-1) (tick i+1)
  | some s => tile (tick i) s

theorem sounds {i : ℕ} (h : i<N) : g.stage i ∪ g.under i=g.sound i := by
  rcases g.ordered h.le with ⟨a,b⟩|⟨a,b⟩ <;>
    rcases g.ordered (Nat.succ_le_of_lt h) with ⟨c,d⟩|⟨c,d⟩ <;>
    norm_num [sound,stage,under,signed,a,b,c,d,tile,fromLane,zone,gap,rail]
  exact union_comm .. 

def rest (i : ℕ) := (⋃ j∈Ico i N, g.sound j) ∪
    ⋃ j∈Icc i N, gap (before j) (untilRow N j)

theorem list_step {i : ℕ} (h : i<N) :
    g.list i = match g.signed i with
    | none => g.list (i+1)
    | some s => (tick i,s)::g.list (i+1) := by
  rw [list,show N-i=N-(i+1)+1 by omega,List.range'_succ,List.filterMap_cons]
  unfold event
  cases g.signed i <;> rfl

theorem rest_step {i : ℕ} (h : i<N) :
    g.rest i=gap (before i) (tick i-1) ∪ g.sound i ∪ g.rest (i+1) := by
  have k : Ico i N = insert i (Ico (i+1) N) := by
    ext j; simp only [mem_Ico,mem_insert_iff]; omega
  have l : Icc i N = insert i (Icc (i+1) N) := by
    ext j; simp only [mem_Icc,mem_insert_iff]; omega
  have t : untilRow N i=tick i-1 := ite_eq_left h
  rw [rest,k,l,biUnion_insert,biUnion_insert,t,rest]
  ac_rfl

theorem merge_gap {i : ℕ} (h : i<N) :
    gap (before i) (tick i-1) ∪ gap (tick i-1) (tick i+1) =
      gap (before i) (before (i+1)) := by
  have a := (enter h).1
  have b : tick i-1≤tick i+1 := by linarith
  unfold gap
  rw [before_next,divide 0 1 a b,divide 2 1 a b]
  ac_rfl

theorem rest_eq {i : ℕ} (hi : i≤N) :
    Spaced (tick N) (before i) (g.list i) ∧
    g.rest i = route (tick N) (before i) (g.list i) := by
  induction hi using Nat.decreasingInduction with
  | self =>
    have k : g.list N=[] := by simp [list]
    rw [k,Spaced,route,rest]
    have t : untilRow N N=tick N := ite_eq_right (by omega)
    simp only [Ico_self,biUnion_empty,empty_union,Icc_self,biUnion_singleton,t,and_true]
    rw [←t]
    exact gap_len (le_refl N)
  | of_succ i h ih =>
    have u := Nat.lt_of_succ_le h
    have w := gap_len u.le
    have v : untilRow N i=tick i-1 := ite_eq_left u
    rw [v] at w
    rw [g.list_step u,g.rest_step u,ih.2,sound]
    cases g.signed i with
    | none =>
      have k : before i≤before (i+1) := by rw [before_next]; linarith
      simp only [merge_gap u]
      exact advance _ ih.1 k
    | some s =>
      rw [before_next] at ih ⊢
      exact ⟨⟨w,ih.1⟩,rfl⟩

end Loom

end
end HardPetal.Warp
