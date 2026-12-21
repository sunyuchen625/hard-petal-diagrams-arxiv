import FlowImmediate

namespace PetalProbability.Flow
open Finset Chance Local Marks Series Lengths HardPetal PetalumaBridge
open scoped Classical
noncomputable section
variable {m : ℕ} {S T D : Finset (H m)} {s : Panel m} {p q : P m}
variable {x y z i j a b u v : H m}
variable {o : Order m} {k t : ℕ}

theorem len {n : ℕ} (a : n∈options) : n≤4 := by
  have := options_mem.mp a;omega
theorem link_neq (h : 20≤m) (x : H m) (d : k∈options) : extra x k∉core x := by
  have u := len d
  have := options_mem.mp d
  simp [extra,core,neq h x (show k≤40 by omega) (show 2≤40 by decide) (by omega)]

def records (x : H m) (k : ℕ) := insert (extra x k) (core x)
def added (x : H m) (k : ℕ) (p : P m) := mark x p ∧ has p (extra x k)
theorem extra_data (h : 20≤m) (x : H m) (d : k∈options) :
    Specifies (added x k) (records x k) 3 :=
  (specifies x).extra (link_neq h x d) (by norm_num [Marks.short,extra])

theorem no_unit (x : H m) (k : ℕ) (i : H m) : Marks.unit i∉records x k := by
  simp [Marks.unit,records,core,extra]
theorem contained (a : k∈options) {t : Link m} (b : t∈records x k) : t.1∈halo x := by
  simp only [records,core,mem_insert,mem_singleton] at b
  rcases b with rfl|rfl|rfl
  · exact in_halo.mpr ⟨k,mem_range.mpr (by have := len a;omega),rfl⟩
  · exact in_halo.mpr ⟨1,mem_range.mpr (by decide),rfl⟩
  exact in_halo.mpr ⟨2,mem_range.mpr (by decide),rfl⟩

theorem read (x : H m) (d : k∈options) : Free (Series.on (added x k)) (halo x) := by
  have a : Free (Series.on (mark x)) (window x) := by rw [Series.on,←panel];exact samples x
  have f : Reads {x▹k,x▹k▹2} (fun p => has p (extra x k)) := reads_adj ..
  refine Reads.subset (common a f) (union_subset (Series.inner x) ?_)
  intro i w
  have t := len d
  rcases mem_insert.mp w with rfl|w
  · exact in_halo.mpr ⟨k,mem_range.mpr (by omega),rfl⟩
  rw [mem_singleton.mp w,span]
  exact in_halo.mpr ⟨_,mem_range.mpr (by omega),rfl⟩

theorem extra_clear (h : 20≤m) (x : H m) (a : k∈options) :
    |jointClear (added x k)-Local.c*Pr (added x k)|≤262656/(N m)^4 := by
  exact (joint_cost h (extra_data h x a) (by decide) (read x a)
    ((radius x).trans (by decide)) (no_unit x k)).trans_eq (by rw [scale];ring)

theorem double_extra (h : 20≤m) (x : H m) (d : k∈options) (e : t∈options) (y : k≠t) :
    Pr (fun p => added x k p ∧ added x t p) ≤ scale m 4 := by
  have l : extra x t∉records x k := by
    rw [records,mem_insert]
    exact not_or.mpr ⟨fun r => y ((at_eq h x (by have := len d;omega : k≤40)
      (by have := len e;omega : t≤40)).mp (congrArg Prod.fst r.symm)),link_neq h x e⟩
  exact ((extra_data h x d).extra l (by norm_num [Marks.short,extra])).pull
    (B:=fun p => added x k p ∧ added x t p) (fun _ w => ⟨w.1,w.2.2⟩) |>.cost h (by decide)

end
end PetalProbability.Flow
