import StrandOrdered

namespace HardPetal.Strand
open AmbientTriangle Vertical Warp Set
noncomputable section
variable {N D i j k : ℕ} {A B : Set V}

variable (g : Web N D)
namespace Web

def others (i : ℕ) := (Finset.Ioo i (i+D)).image g.c
def silent (i : ℕ) := g.fromLane i=g.toLane i

theorem other_at {x : ℝ} :
    x∈g.others i ↔ ∃ j, i<j ∧ j< i+D ∧ g.c j=x := by simp [others,and_assoc]

theorem different (h : i<N) {x : ℝ} (e : x∈g.others i) :
    g.c i≠x ∧ g.c (i+D)≠x := by
  obtain ⟨j,l,r,rfl⟩ := (g.other_at).mp e
  exact ⟨fun a => l.ne (g.unique h le_rfl (by omega) l.le r.le a),
    fun a => r.ne (g.unique h l.le r.le (by omega) le_rfl a.symm)⟩

theorem from_set (i : ℕ) : g.active i=insert (g.c i) (g.others i) := by
  have := g.count
  ext x
  rw [g.active_at,Finset.mem_insert,g.other_at]
  constructor
  · rintro ⟨j,k,t,rfl⟩
    rcases k.eq_or_lt with rfl|p
    · exact .inl rfl
    exact .inr ⟨_,p,t,rfl⟩
  rintro (rfl|⟨j,k,t,rfl⟩)
  · exact ⟨_,le_rfl,by omega,rfl⟩
  exact ⟨_,k.le,t,rfl⟩

theorem to_set (i : ℕ) : g.active (i+1)=insert (g.c (i+D)) (g.others i) := by
  have := g.count
  ext x
  rw [g.active_at,Finset.mem_insert,g.other_at]
  constructor
  · rintro ⟨j,k,t,rfl⟩
    rcases (show j≤ i+D by omega).eq_or_lt with rfl|p
    · exact .inl rfl
    exact .inr ⟨j,by omega,p,rfl⟩
  rintro (rfl|⟨j,k,t,rfl⟩)
  · exact ⟨i+D,by omega,by omega,rfl⟩
  exact ⟨j,by omega,by omega,rfl⟩

theorem from_order (i : ℕ) : g.fromLane i=order (g.others i) (g.c i) := by
  simp [fromLane,pos,rank,g.from_set,order,Finset.filter_insert]
theorem to_order (i : ℕ) : g.toLane i=order (g.others i) (g.c (i+D)) := by
  simp [toLane,pos,rank,g.to_set,order,Finset.filter_insert]

theorem extra {t : Finset ℝ} {x : ℝ} (a : x∉t) (y : ℝ) :
    (order (insert x t) y : ℝ)=(order t y:ℝ)+(if x<y then 1 else 0) := by
  simp only [order,Finset.filter_insert]
  split <;> simp [a]

theorem before_ord (h : i<N) (x : ℝ) :
    g.rank i x=(order (g.others i) x:ℝ)+(if g.c i<x then 1 else 0) := by
  rw [rank,g.from_set,extra (fun e => (g.different h e).1 rfl)]

theorem after_ord (h : i<N) (x : ℝ) :
    g.rank (i+1) x=(order (g.others i) x:ℝ)+(if g.c (i+D)<x then 1 else 0) := by
  rw [rank,g.to_set,extra (fun e => (g.different h e).2 rfl)]

theorem silent_eq (h : i<N) (s : g.silent i) {x : ℝ} (m : x∈g.others i) :
    g.rank i x=g.rank (i+1) x := by
  have a := g.different h m
  have t : x∈g.active i := by rw [g.from_set];exact Finset.mem_insert_of_mem m
  have b : x∈g.active (i+1) := by rw [g.to_set];exact Finset.mem_insert_of_mem m
  have d : g.c i<x ↔ g.c (i+D)<x := by
    have v : g.rank i (g.c i)=g.rank (i+1) (g.c (i+D)) := s
    constructor
    · intro e
      by_contra! r
      have u := g.rank_strict (g.member (i:=i) le_rfl (by have := g.count;omega)) e
      have z := g.rank_strict b (lt_of_le_of_ne r a.2.symm)
      rw [g.before_ord h x,ite_eq_left e] at u
      rw [g.after_ord h x,ite_eq_right (not_lt_of_ge r)] at z
      unfold rank at u z v;norm_cast at u z v;omega
    intro e
    by_contra! r
    have u := g.rank_strict (g.member (i:=i+1) (j:=i+D) (by have := g.count;omega) (by omega)) e
    have z := g.rank_strict t (lt_of_le_of_ne r a.1.symm)
    rw [g.after_ord h x,ite_eq_left e] at u
    rw [g.before_ord h x,ite_eq_right (not_lt_of_ge r)] at z
    unfold rank at u z v;norm_cast at u z v;omega
  simp only [g.before_ord h x,g.after_ord h x,d]

end Web

end
end HardPetal.Strand
