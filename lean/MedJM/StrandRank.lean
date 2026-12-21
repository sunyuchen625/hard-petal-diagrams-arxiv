import StrandRails

namespace HardPetal.Strand
open AmbientTriangle Vertical Warp Set
noncomputable section
variable {N D i j k : ℕ} {A B : Set V}

variable (g : Web N D)
namespace Web

def order (t : Finset ℝ) (x : ℝ) := (t.filter (·<x)).card

theorem strict {t : Finset ℝ} {x y : ℝ} (k : x∈t) (h : x<y) : order t x < order t y := by
  apply Finset.card_lt_card
  refine ⟨fun _ a => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp a).1,(Finset.mem_filter.mp a).2.trans h⟩,?_⟩
  exact fun e => (lt_irrefl x) (Finset.mem_filter.mp (e (Finset.mem_filter.mpr ⟨k,h⟩))).2

theorem small {t : Finset ℝ} {x : ℝ} (k : x∈t) : order t x<t.card :=
  Finset.card_lt_card ⟨Finset.filter_subset _ _,
    fun e => (lt_irrefl x) (Finset.mem_filter.mp (e k)).2⟩

theorem all_orders (t : Finset ℝ) :
    t.image (order t)=Finset.range t.card := by
  apply Finset.eq_of_subset_of_card_le
  · exact Finset.image_subset_iff.mpr fun _ m => Finset.mem_range.mpr (small m)
  rw [Finset.card_range,Finset.card_image_of_injOn]
  intro x a y b e
  exact le_antisymm (le_of_not_gt (fun h => (strict b h).ne e.symm))
    (le_of_not_gt (fun h => (strict a h).ne e))

def active (i : ℕ) := (Finset.Ico i (i+D)).image g.c
def rank (i : ℕ) (x : ℝ) : ℝ := order (g.active i) x
def pos (i j : ℕ) := g.rank i (g.c j)
def positions (i : ℕ) (x u : ℝ) := x∈g.active i ∧ u=g.rank i x

theorem active_at {x : ℝ} : x∈g.active i ↔ ∃ j, i≤j ∧ j< i+D ∧ g.c j=x := by
  simp [active,and_assoc]

theorem member (l : i≤j) (k : j< i+D) : g.c j∈g.active i := (g.active_at).mpr ⟨j,l,k,rfl⟩

theorem unique (h : i<N) (p : i≤j) (q : j≤ i+D) (l : i≤k) (t : k≤ i+D)
    (e : g.c j=g.c k) : j=k := by
  have d := g.less
  have := (g.same j k (by omega) (by omega)).mp e;omega

theorem card (h : i≤N) : (g.active i).card=D := by
  have v : Set.InjOn g.c ↑(Finset.Ico i (i+D)) := by
    intro j a k b e
    have p := Finset.mem_Ico.mp a
    have q := Finset.mem_Ico.mp b
    have t := g.less
    have := (g.same j k (by omega) (by omega)).mp e
    omega
  rw [active,Finset.card_image_of_injOn v,Nat.card_Ico,Nat.add_sub_cancel_left]

theorem order_range (h : i≤N) :
    (g.active i).image (order (g.active i))=Finset.range D := by
  rw [all_orders,g.card h]

theorem rank_strict {x y : ℝ} (u : x∈g.active i) (l : x<y) : g.rank i x<g.rank i y := by
  unfold rank
  exact_mod_cast strict u l

theorem position_order {x u v w : ℝ} (a : g.positions i x u) (b : g.positions i v w) :
    (x≤v → u≤w) ∧ (x<v → u<w) := by
  rw [a.2,b.2]
  exact ⟨fun h => h.lt_or_eq.elim (fun e => (g.rank_strict a.1 e).le) (fun e => by rw [e]),
    fun h => g.rank_strict a.1 h⟩

end Web

end
end HardPetal.Strand
