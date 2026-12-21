import DrawingBlocks

namespace HardPetal.Drawing
open AmbientTriangle Vertical Warp Set

def near (x a b : ℤ) (p : Node) :=
  decide (p.2.2 < 2 ∨ p.2.2=2 ∧ (p.1≠2*x ∨ p.2.1=a ∨ p.2.1=b))

def clear (x a b : ℤ) (e : Edge) :=
  decide (e.1.1=e.2.1 ∧ e.1.1≠2*x) ||
    (near x a b e.1 && near x a b e.2 && decide (e.1.2.2<2 ∨ e.2.2.2<2))

variable {x a b L R : ℤ} {y z : ℝ} {l r s : Lines}

theorem below {p : Node} (k : near x a b p=true) (v : here p=((x:ℝ),y,z)) :
    z<1 ∨ z=1 ∧ (y=a/2 ∨ y=b/2) := by
  simp only [near,decide_eq_true_eq] at k
  simp only [here,Prod.mk.injEq] at v
  have h : p.1=2*x := by exact_mod_cast (show (p.1:ℝ)=2*x by linarith [v.1])
  rcases k with d|⟨d,m|m|m⟩
  · left
    linarith [v.2.2,show (p.2.2:ℝ)<2 by exact_mod_cast d]
  · contradiction
  · right; rw [←v.2.2,←v.2.1,d,m]; norm_num
  right;rw [←v.2.2,←v.2.1,d,m]; norm_num

theorem inner {p q : Node} (s : near x a b p=true) (t : near x a b q=true)
    (g : p.2.2<2 ∨ q.2.2<2) {u : ℝ} (l : 0<u) (r : u<1) :
    blend u (here p).2.2 (here q).2.2<1 := by
  simp only [near,decide_eq_true_eq] at s t
  have e : (p.2.2:ℝ)≤2 := by exact_mod_cast (show p.2.2≤2 by omega)
  have f : (q.2.2:ℝ)≤2 := by exact_mod_cast (show q.2.2≤2 by omega)
  simp only [here,blend]
  rcases g with h|h
  · have d : (p.2.2:ℝ)<2 := by exact_mod_cast h
    nlinarith [mul_pos (sub_pos.mpr r) (sub_pos.mpr d), mul_nonneg l.le (sub_nonneg.mpr f)]
  have d : (q.2.2:ℝ)<2 := by exact_mod_cast h
  nlinarith [mul_pos l (sub_pos.mpr d), mul_nonneg (sub_nonneg.mpr r.le) (sub_nonneg.mpr e)]

theorem clear_set (h : l.all (clear x a b)=true) (p : ((x:ℝ),y,z)∈shape l) :
    z<1 ∨ z=1 ∧ (y=a/2 ∨ y=b/2) := by
  obtain ⟨⟨f,g⟩,m,e⟩ := shape_mem.mp p
  have s := List.all_eq_true.mp h _ m
  change ((x:ℝ),y,z)∈arc (here f) (here g) at e
  obtain ⟨t,u,v,w⟩ := interp.mp e
  simp only [clear,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at s
  rcases s with ⟨d,k⟩|⟨⟨i,j⟩,b⟩
  · have c := (Prod.mk.inj w).1
    simp only [←d,stay] at c
    exact (k (by exact_mod_cast (show (f.1:ℝ)=2*x by linarith))).elim
  rcases u.eq_or_lt with rfl|u
  · apply below i; simpa [here,blend] using w
  rcases v.eq_or_lt with rfl|v
  · apply below j; simpa [here,blend] using w
  left; rw [←(Prod.mk.inj (Prod.mk.inj w).2).2];exact inner i j b u v

theorem detour (k : L<a) (g : a+8≤b) (h : b<R)
    (c : l.all (clear x a b)=true) :
    Iso (shape (l++[railE x a b])) (shape (l++bendE x a b L R)) := by
  rw [append,append,tail,bend_eq,line_rail]
  apply Strand.around _ _ _ (poly _) (fun _ _ => clear_set c)
  · exact div_lt_div_of_pos_right (by exact_mod_cast k) (by norm_num)
  · linarith [show (a:ℝ)+8≤b by exact_mod_cast g]
  exact div_lt_div_of_pos_right (by exact_mod_cast h) (by norm_num)

end HardPetal.Drawing
