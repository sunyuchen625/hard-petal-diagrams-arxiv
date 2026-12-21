import BoardDrop

namespace HardPetal.Board
open AmbientTriangle Vertical Warp Set
noncomputable section

variable {A : Set V} {u v a b m n x y z w t h : ℝ}

theorem Window.agree (r : Window A u v a b m n)
    (p : liftUp u v a b m n x y z w)
    (q : liftUp u v a b m n x y t h) : z=t ∧ w=h := by
  have tip (e : deck u v m n x y t h) :
      (x=u → y=m ∧ t=0 ∧ h=1) ∧ (x=v → y=n ∧ t=0 ∧ h=1) := by
    obtain ⟨k,_,_,rfl,rfl,rfl,rfl⟩ := e
    constructor
    · intro g
      rw [uniq_step r.lt.ne (g.trans (step_zero ..).symm),cross_left zero_le_one,trench_left zero_le_one]
      simp
    · intro g
      rw [uniq_step r.lt.ne (g.trans (step_end ..).symm),cross_right (by norm_num : (2:ℝ)≤3),
        trench_right (by norm_num : (2:ℝ)≤3)];simp
  have side1 (p : rise u a m x y z w) (q : deck u v m n x y t h) : z=t ∧ w=h := by
    obtain ⟨g,rfl,rfl⟩ := (tip q).1 p.1
    rw [g] at p;exact p.tip r.am
  have side2 (p : rise v b n x y z w) (q : deck u v m n x y t h) : z=t ∧ w=h := by
    obtain ⟨g,rfl,rfl⟩ := (tip q).2 p.1
    rw [g] at p;exact p.tip r.bn
  rcases p with p|p|p <;> rcases q with q|q|q
  · exact rise.unique r.am p q
  · exact (r.lt.ne (p.1.symm.trans q.1)).elim
  · exact side1 p q
  · exact (r.lt.ne (q.1.symm.trans p.1)).elim
  · exact rise.unique r.bn p q
  · exact side2 p q
  · obtain ⟨k,_,_,i,j,rfl,rfl⟩ := p
    rw [uniq_step r.lt.ne (i.symm.trans (q.1.trans (step_zero ..).symm))] at j ⊢
    rw [j,cross_left zero_le_one] at q
    rw [trench_left zero_le_one,neg_zero]
    exact ⟨(q.tip r.am).1.symm,(q.tip r.am).2.symm⟩
  · obtain ⟨k,_,_,i,j,rfl,rfl⟩ := p
    rw [uniq_step r.lt.ne (i.symm.trans (q.1.trans (step_end ..).symm))] at j ⊢
    rw [j,cross_right (by norm_num : (2:ℝ)≤3)] at q
    rw [trench_right (by norm_num : (2:ℝ)≤3),sub_self]
    exact ⟨(q.tip r.bn).1.symm,(q.tip r.bn).2.symm⟩
  · obtain ⟨i,_,_,g,_,rfl,rfl⟩ := p
    obtain ⟨j,_,_,k,_,rfl,rfl⟩ := q
    rw [uniq_step r.lt.ne (g.symm.trans k)]
    exact ⟨rfl,rfl⟩

theorem Window.clear (r : Window A u v a b m n)
    (p : (x,y,t)∈A) (g : liftUp u v a b m n x y z w) :
    t≤z ∧ t≤w ∧ (t=z ↔ t=w) := by
  have l : span u v x := by
    rcases g with g|g|⟨i,h,k,rfl,_⟩
    · rw [g.1];exact span.left ..
    · rw [g.1];exact span.right ..
    exact step_span h k _ _
  obtain rfl := r.stripe _ _ _ p l
  have k := r.void _ _ p
  rcases g with g|g|⟨i,_,_,_,rfl,_⟩
  · exact g.order (fun e => k (e.symm ▸ span.left ..))
  · exact g.order (fun e => k (e.symm ▸ span.right ..))
  exact (k (cross_span ..)).elim

theorem Window.safe (r : Window A u v a b m n) :
    Safe (fun x y z w => ((x,y,z)∈A ∧ w=z) ∨ liftUp u v a b m n x y z w) := by
  rintro x y z w t h (⟨p,rfl⟩|p) (⟨q,rfl⟩|q)
  · exact ⟨id,id⟩
  · have ⟨_,l,e⟩ := r.clear p q
    exact ⟨fun _ => l,fun k => l.lt_of_ne (mt e.mpr k.ne)⟩
  · have ⟨l,_,e⟩ := r.clear q p
    exact ⟨fun k => (e.mp (le_antisymm l k)).ge,fun k => (not_lt.mpr l k).elim⟩
  obtain ⟨rfl,rfl⟩ := r.agree p q
  exact ⟨fun _ => le_rfl,fun k => (lt_irrefl _ k).elim⟩

end
end HardPetal.Board
