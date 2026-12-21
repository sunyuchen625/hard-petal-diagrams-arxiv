import LocalDual

namespace PetalProbability.Local
open Finset Chance
open scoped Classical
noncomputable section
variable {m : ℕ} {S T D : Finset (H m)} {s : Panel m} {p q : P m}
variable {x y z i j : H m}

def Solid (S : Finset (H m)) := NoHole S (Equiv.refl _)

theorem image_eq (a : q∈pool S p) : S.image q=S.image p :=
  image_congr fun i b => inside.mp a i b

theorem dense (a : Solid S) (b : q∈pool (S.image p) p.symm) : NoHole (S.image p) q := by
  have g (x : H m) : q x∈S ↔ x∈S.image p := by
    constructor
    · intro v
      have k := inside.mp b _ (mem_image_of_mem p v)
      rw [Equiv.symm_apply_apply] at k
      exact q.injective k ▸ mem_image_of_mem p v
    intro v
    obtain ⟨i,t,rfl⟩ := mem_image.mp v
    rwa [inside.mp b _ (mem_image_of_mem p t),Equiv.symm_apply_apply]
  intro x t u y v z d
  exact a _ (mt (g x).mp t) _ ((g u).mpr y) _ ((g v).mpr z) (q.injective.ne d)

theorem fixed_block (S : Finset (H m)) : Reads S (block S) := by
  intro p q e
  unfold block count
  apply sum_congr rfl
  intro i h
  dsimp only
  ·
    obtain ⟨a,b⟩ := fixed_both.mp h
    rw [edge,edge,e _ a,e _ b]

theorem fixed_pair (S : Finset (H m)) : Reads S (collision S) := by
  intro p q e
  unfold collision
  rw [ordered,ordered]
  change block S p^2-block S p=block S q^2-block S q
  rw [fixed_block S e]

def level (S : Finset (H m)) (p : P m) := avg (pool (S.image p) p.symm) (freeScore (S.image p))

theorem within_pool (h : 20≤m) (d : S.card≤8) (p : P m) :
    |avg (pool S p) score-level S p|≤4100/N m*block S p+collision S p := by
  let D := S.image p
  have b := (card_image_le (s:=S) (f:=p)).trans d
  have g := correction h (by change (S.image p).card≤15;omega) (pool_free D p.symm)
  have l {F : P m → ℝ} (k : Reads D F) :
      avg (pool D p.symm) F=F p.symm :=
    (same (g:=fun _ => F p.symm) fun _ r => k (inside.mp r)).trans (const (self ..) _)
  rw [l (fixed_block D),l (fixed_pair D)] at g
  dsimp only [D] at g
  rw [dual,dual_collision,←invert,show (fun r : P m => score r.symm)=score from funext symmetric] at g
  exact g

theorem far_equal (e : ∀ i∉T, p i=q i) : farScore T p=farScore T q := by
  have y (i : H m) (t : i∉touch T) : edge i p=edge i q := by
    have k := mt within.mpr t
    simp only [not_or] at k
    rw [edge,edge,e _ k.1,e _ k.2.1]
  have z : off T p=off T q := propext ⟨fun a i b => by rw [←y i b];exact a i b,
    fun a i b => by rw [y i b];exact a i b⟩
  unfold farScore
  rw [z]
  exact congrArg (fun v => bit (off T q)+c*v) (sum_congr rfl fun i t =>
    congrArg bit (y i (mem_compl.mp t)))

theorem far_compare (p q : P m) (a : S.image p⊆T) (b : S.image q⊆T) :
    avg (pool (S.image p) p.symm) (farScore T)=avg (pool (S.image q) q.symm) (farScore T) := by
  rw [←invert,←invert]
  obtain ⟨r,u,v⟩ := Chance.extend S p q
  let e : Equiv.Perm (P m) := Equiv.equivCongr (Equiv.refl _) r
  have t (w) : w∈pool S p ↔ e w∈pool S q := by
    rw [inside,inside]
    exact ⟨fun l i k => (congrArg r (l i k)).trans (u i k),
      fun l i k => r.injective ((l i k).trans (u i k).symm)⟩
  unfold avg
  rw [card_equiv e t]
  congr 1
  refine sum_equiv e t fun w _ => far_equal fun i k => ?_
  change w.symm i=w.symm (r.symm i)
  exact congrArg w.symm (r.eq_symm_apply.mpr (v i (mt (@a i) k) (mt (@b i) k)))

end
end PetalProbability.Local
