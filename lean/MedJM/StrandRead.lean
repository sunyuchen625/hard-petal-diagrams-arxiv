import StrandBlock

namespace HardPetal.Strand
open AmbientTriangle Vertical Warp Set
noncomputable section
variable {N D i j k : ℕ} {A B : Set V}

open Loom (strip zone before untilRow gap_len before_next slot rooms inter phase slots_disjoint inter_disjoint separate enter exit)

structure Trace (g : Web N D) where
  signed : ℕ → Option Bool
  ok : g.follows signed

namespace Trace
variable {g : Web N D} (v : Trace g)

def event (i : ℕ) : Option (ℝ × Bool) := (v.signed i).map (Prod.mk (tick i))

def list (i : ℕ) := (List.range' i (N-i)).filterMap v.event

def sound (i : ℕ) :=
  match v.signed i with
  | none => band D (tick i-1) (tick i+1)
  | some s => block D (tick i) s

theorem sounds {i : ℕ} (h : i<N) :
    g.tight i ∪ (⋃ j∈Ioo i (i+D), g.under i j)=v.sound i := by
  have p := v.ok i h
  unfold sound
  cases e : v.signed i with
  | none => rw [e] at p;exact g.silent_block h (g.silent_of p)
  | some b => rw [e] at p;exact g.active_block h p

def rest (i : ℕ) := (⋃ j∈Ico i N, v.sound j) ∪
    ⋃ j∈Icc i N, band D (before j) (untilRow N j)

theorem list_step {i : ℕ} (h : i<N) :
    v.list i = match v.signed i with
    | none => v.list (i+1)
    | some s => (tick i,s)::v.list (i+1) := by
  rw [list,show N-i=N-(i+1)+1 by omega,List.range'_succ,List.filterMap_cons]
  unfold event
  cases v.signed i <;> rfl

theorem rest_step {i : ℕ} (h : i<N) :
    v.rest i=band D (before i) (tick i-1) ∪ v.sound i ∪ v.rest (i+1) := by
  have k : Ico i N = insert i (Ico (i+1) N) := by
    ext j; simp only [mem_Ico,mem_insert_iff]; omega
  have l : Icc i N = insert i (Icc (i+1) N) := by
    ext j; simp only [mem_Icc,mem_insert_iff]; omega
  have t : untilRow N i=tick i-1 := ite_eq_left h
  rw [rest,k,l,biUnion_insert,biUnion_insert,t,rest]
  ac_rfl

theorem merge_gap (D : ℕ) {i : ℕ} (h : i<N) :
    band D (before i) (tick i-1) ∪ band D (tick i-1) (tick i+1) =
      band D (before i) (before (i+1)) := by
  have a := (enter h).1
  have b : tick i-1≤tick i+1 := by linarith
  unfold band
  rw [before_next]
  simp_rw [divide _ _ a b]
  ext x
  simp only [mem_union,mem_iUnion]
  grind

theorem rest_eq {i : ℕ} (hi : i≤N) :
    Spaced (tick N) (before i) (v.list i) ∧
    v.rest i = path D (tick N) (before i) (v.list i) := by
  induction hi using Nat.decreasingInduction with
  | self =>
    have k : v.list N=[] := by simp [list]
    rw [k,Spaced,path,rest]
    have t : untilRow N N=tick N := ite_eq_right (by omega)
    simp only [Ico_self,biUnion_empty,empty_union,Icc_self,biUnion_singleton,t,and_true]
    rw [←t]
    exact gap_len (le_refl N)
  | of_succ i h ih =>
    have u := Nat.lt_of_succ_le h
    have w := gap_len u.le
    have v₁ : untilRow N i=tick i-1 := ite_eq_left u
    rw [v₁] at w
    rw [v.list_step u,v.rest_step u,ih.2,sound]
    cases v.signed i with
    | none =>
      have k : before i≤before (i+1) := by rw [before_next]; linarith
      simp only [merge_gap D u]
      exact lead D _ ih.1 k
    | some s =>
      rw [before_next] at ih ⊢
      exact ⟨⟨w,ih.1⟩,rfl⟩


end Trace
end
end HardPetal.Strand
