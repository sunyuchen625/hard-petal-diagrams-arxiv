import StrandRank

namespace HardPetal.Strand
open AmbientTriangle Vertical Warp Set
noncomputable section
variable {N D i j k : ℕ} {A B : Set V}

variable (g : Web N D)
namespace Web

open Loom (strip zone before untilRow gap_len before_next slot rooms inter phase slots_disjoint inter_disjoint separate enter exit)

theorem loop : g.positions N=g.positions 0 := by
  have v : g.active N=g.active 0 := by
    ext x
    rw [active_at,active_at]
    constructor
    · rintro ⟨j,s,a,rfl⟩
      obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le s
      exact ⟨b,by omega,by omega,(g.back (by omega)).symm⟩
    rintro ⟨j,_,a,rfl⟩
    exact ⟨N+j,by omega,by omega,g.back (by omega)⟩
  funext x u
  simp only [positions,rank,v]

def fromLane (i : ℕ) := g.pos i i
def toLane (i : ℕ) := g.pos (i+1) (i+D)

def above (y x v : ℝ) :=
  ∃ i<N, slot i y ∧ x=blend (phase (tick i) y) (g.c i) (g.c (i+D)) ∧
    v=blend (phase (tick i) y) (g.fromLane i) (g.toLane i)

def below (y x v : ℝ) :=
  (∃ i≤N, inter N i y ∧ g.positions i x v) ∨
  (∃ i<N, rooms i y ∧ x∈g.active i ∧ x∈g.active (i+1) ∧
    v=blend ((y-tick i+1)/2) (g.rank i x) (g.rank (i+1) x))

def sorting (y z x v : ℝ) :=
  (z<1 → g.above y x v) ∧ (z=1 → g.below y x v) ∧ (1<z → g.positions 0 x v)

theorem below_order {x v u w y : ℝ} (a : g.below y x v) (b : g.below y u w) :
    (x≤u → v≤w) ∧ (x<u → v<w) := by
  rcases a with ⟨i,h,p,l⟩|⟨i,h,p,l,m,t⟩ <;> rcases b with ⟨j,k,q,r⟩|⟨j,k,q,r,s,d⟩
  · obtain rfl := inter_disjoint h k p q
    exact g.position_order l r
  · exact (separate k h q p).elim
  · exact (separate h k p q).elim
  obtain rfl := slots_disjoint (show slot i y from ⟨p.1.le,p.2.le⟩)
    (show slot j y from ⟨q.1.le,q.2.le⟩)
  rw [t,d]
  have a (e : x<u) := Board.order_blend (show 0≤(y-tick i+1)/2 by linarith [p.1])
    (show (y-tick i+1)/2≤1 by linarith [p.2]) (g.rank_strict l e) (g.rank_strict m e)
  exact ⟨fun e => e.lt_or_eq.elim (fun b => (a b).le) (fun b => by rw [b]),a⟩

theorem sorting_safe : Safe g.sorting := by
  intro y z x v u w a b
  rcases lt_trichotomy z 1 with t|t|t
  · obtain ⟨i,_,e,rfl,rfl⟩ := a.1 t
    obtain ⟨j,_,f,rfl,rfl⟩ := b.1 t
    obtain rfl := slots_disjoint e f
    simp
  · exact g.below_order (a.2.1 t) (b.2.1 t)
  · exact g.position_order (a.2.2 t) (b.2.2 t)

theorem cut {x v : ℝ} (e : g.positions 0 x v) :
    g.below (-4) x v ∧ g.below (tick N) x v := by
  have a : before 0=(-4) := rfl
  have b : untilRow N N=tick N := ite_eq_right (by omega)
  refine ⟨.inl ⟨0,Nat.zero_le _,?_,e⟩,.inl ⟨N,le_rfl,?_,by rwa [g.loop]⟩⟩
  · rw [←a];exact ⟨le_rfl,(gap_len (Nat.zero_le N)).le⟩
  · rw [←b];exact ⟨(gap_len (le_refl N)).le,le_rfl⟩


end Web

end
end HardPetal.Strand
