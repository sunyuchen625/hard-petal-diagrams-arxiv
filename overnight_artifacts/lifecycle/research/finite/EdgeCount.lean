import ArcFlip

/-! Count undirected common edges by their two possible orientations. -/
namespace PetalProbability.Switch
open Finset
variable {m : ℕ} {d i : Height m}

def up (x y : Height m) := if y=x+1 then 1 else 0
def touch (x y : Height m) := up x y + up y x
def edge (p : Cycle m) (i : Height m) := touch (p i) (p (i+1))
def count (p : Cycle m) := ∑ i, edge p i

theorem touch_symm (x y : Height m) : touch x y=touch y x := Nat.add_comm _ _

theorem touch_unit (x : Height m) : touch x (x+1) = 1 := by
  simp [touch,up,(two x).symm]

theorem count_zero (p : Cycle m) : count p=0 ↔ gapFree p := by
  rw [count,sum_eq_zero_iff_of_nonneg (by intros; omega)]
  simp [edge,touch,up,gapFree]

theorem rotate (p : Cycle m) (s : Height m) : count ((Equiv.addLeft s).trans p)=count p := by
  unfold count
  rw [← Equiv.sum_comp (Equiv.addLeft s) (edge p)]
  apply sum_congr rfl
  intro i _
  simp [edge,add_assoc]

theorem internal (p : Cycle m) (a : i≠0) (b : i≠d) :
    edge (turn p d) i=edge p (edges d i) := by
  rcases edge_map a b with ⟨l,r⟩|⟨l,r⟩
  · simp only [edge,turn,Equiv.trans_apply,l,r]
  · simp only [edge,turn,Equiv.trans_apply,l,r]; exact touch_symm _ _

theorem boundary (p : Cycle m) (h : d≠0) :
    count (turn p d)+touch (p 0) (p 1)+touch (p d) (p (d+1)) =
    count p+touch (p 0) (p d)+touch (p 1) (p (d+1)) := by
  have f (i : Height m) :
      edge (turn p d) i+(if i=0 then touch (p 0) (p 1) else 0)+
        (if i=d then touch (p d) (p (d+1)) else 0) =
      edge p (edges d i)+(if i=0 then touch (p 0) (p d) else 0)+
        (if i=d then touch (p 1) (p (d+1)) else 0) := by
    by_cases a : i=0
    · subst i; simp [edge,turn,rev_zero,rev_one h,edges_zero,h.symm,add_comm]
    by_cases b : i=d
    · subst i; simp [edge,turn,rev_end h,rev_next,edges_end,h,add_comm]
    simp [a,b,internal p a b]
  have e:=sum_congr (s₁:=univ) rfl (fun i _ => f i)
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,↓reduceIte,
    Equiv.sum_comp (edges d) (edge p)] at e
  exact e

theorem endpoint (p : Cycle m) (s : d=1 ∨ d=last m) :
    count (turn p d)=count p := by
  rcases s with rfl|rfl
  · have := boundary p (idx m).1
    omega
  · have := boundary p (idx m).2.1
    rw [last_next,touch_symm (p (last m)),touch_symm (p 1)] at this
    omega

theorem changes (p : Cycle m) (h : d≠0) (b : p d=p 0+1)
    (a : d≠1) (c : d≠last m) :
    count p+1+touch (p 1) (p (d+1)) =
      count (turn p d)+up (p 1) (p 0)+up (p d) (p (d+1)) := by
  have u : p 1≠p 0+1 := by rw [← b]; exact p.injective.ne a.symm
  have i : d+1 ≠ 0 := by
    rw [← last_next m]; exact fun e => c (add_right_cancel e)
  have v : p d≠p (d+1)+1 := by rw [b]; exact fun e => i (p.injective (add_right_cancel e)).symm
  have r : touch (p 0) (p d)=1 := by rw [b,touch_unit]
  have k:=boundary p h
  rw [r,show touch (p 0) (p 1) = up (p 1) (p 0) by simp [touch,up,u],
    show touch (p d) (p (d+1))=up (p d) (p (d+1)) by simp [touch,up,v]] at k
  exact k.symm

end PetalProbability.Switch
#print axioms PetalProbability.Switch.endpoint
#print axioms PetalProbability.Switch.changes
