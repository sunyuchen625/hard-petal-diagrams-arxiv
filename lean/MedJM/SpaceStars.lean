import SpacePull

namespace HardPetal.Space
open AmbientTriangle Flat Set Metric Filter Topology Warp CompactSphere
noncomputable section
variable {G : Type} [Group G] {A B S T : Set V} {p q : V} {r R L : ℝ}

open scoped unitInterval

def star (p : V) (r s : ℝ) :=
  ball p r ∩ (Flat.away p.1 p.2.2 ∪ {x | s*p.2.1<s*x.2.1})

def apex (p : V) (r s : ℝ) : V := (p.1,p.2.1+s*(r/2),p.2.2)

theorem star_open (p : V) (r s : ℝ) : IsOpen (star p r s) := by
  have a : IsOpen (Flat.away p.1 p.2.2) :=
    (isOpen_ne_fun continuous_fst (continuous_const (y:=p.1))).union
      (isOpen_ne_fun (by fun_prop : Continuous (fun x : V => x.2.2)) (continuous_const (y:=p.2.2)))
  apply isOpen_ball.inter (a.union _)
  exact isOpen_lt continuous_const (by fun_prop)

theorem within (p : V) (r s : ℝ) : star p r s ⊆ remove (ball p r) p := by
  rintro q ⟨a,b⟩
  refine ⟨a,?_⟩
  rintro (rfl : q=p)
  rcases b with (t|t)|t
  · exact t rfl
  · exact t rfl
  exact lt_irrefl (s*q.2.1) t

theorem joined (p : V) (r : ℝ) :
    star p r 1 ∪ star p r (-1)=remove (ball p r) p := by
  refine Subset.antisymm (union_subset (within ..) (within ..)) ?_
  rintro q ⟨a,b⟩
  by_cases g : q∈Flat.away p.1 p.2.2
  · exact .inl ⟨a,.inl g⟩
  simp [Flat.away] at g
  have t : q.2.1≠p.2.1 := fun e => b (show q=p from Prod.ext g.1 (Prod.ext e g.2))
  rcases t.lt_or_gt with l|l
  · exact .inr ⟨a,.inr (by simpa using l)⟩
  exact .inl ⟨a,.inr (by simpa using l)⟩

theorem both (p : V) (r : ℝ) :
    star p r 1 ∩ star p r (-1)=ball p r ∩ Flat.away p.1 p.2.2 := by
  ext x
  simp only [star,mem_union,mem_inter_iff,mem_ofPred_eq,one_mul,neg_mul,neg_lt_neg_iff]
  grind

theorem centered (h : 0<r) (p : V) {s : ℝ} (g : s=1 ∨ s= -1) :
    apex p r s∈ball p r ∧ s*p.2.1<s*(apex p r s).2.1 := by
  rcases g with rfl|rfl <;> simp [apex,mem_ball,Prod.dist_eq,max_lt_iff,h,abs_of_pos h]

theorem straight {s : ℝ} (h : 0<r) (g : s=1 ∨ s= -1) (u : q∈star p r s) (t : I) :
    (1-t.val) • apex p r s+t.val • q∈remove (ball p r) p := by
  obtain ⟨a,m⟩ := centered h p g
  have k := (convex_ball p r) a u.1 (sub_nonneg.mpr t.2.2) t.2.1 (by ring)
  refine ⟨k,?_⟩
  rintro (e : _=p)
  have v (x y : ℝ) (d : (1-t.val)*x+t.val*y=x) : t.val=0 ∨ y=x := by
    have := mul_eq_zero.mp (show t.val*(y-x)=0 by linarith)
    exact this.imp_right sub_eq_zero.mp
  have b : q.1=p.1 ∧ q.2.2=p.2.2 := by
    by_cases l : t.val=0
    · rw [l] at e
      simp only [sub_zero,one_smul,zero_smul,add_zero] at e
      rw [e] at m;exact m.false.elim
    exact ⟨(v _ _ (congrArg Prod.fst e)).resolve_left l,
      (v _ _ (congrArg (fun x : V => x.2.2) e)).resolve_left l⟩
  have c : s*p.2.1<s*q.2.1 := u.2.resolve_left (by simp [Flat.away,b])
  have l : s*p.2.1<s*((1-t.val) • apex p r s+t.val • q).2.1 := by
    have z : IsLinearMap ℝ (fun x : V => s*x.2.1) :=
      ⟨by intros;simp [mul_add],by intros;simp;ring⟩
    exact (convex_halfSpace_gt z (s*p.2.1)) m c (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel ..)
  rw [e] at l;exact l.false

theorem star_frame (C : Atlas (remove A p) G) (h : 0<r) (v : ball p r ⊆ A)
    {s : ℝ} (g : s=1 ∨ s= -1) : ∃ u, Triv C (star p r s) u := by
  let H : I × V → V := fun z => (1-z.1.val) • apex p r s+z.1.val • z.2
  have j : Continuous H := by unfold H;fun_prop
  have k : ∀ t q, q∈star p r s → H (t,q)∈remove A p :=
    fun t _ z => inter_subset_inter v Subset.rfl (straight h g z t)
  obtain ⟨u,a⟩ := transport j k (C:=C) (f:=fun _ => 1)
    (by simpa [H] using (Flat.constant (p:=apex p r s) (S:=star p r s) C))
  rw [show (fun x => H (1,x))=id by funext x;simp [H]] at a
  exact ⟨u,a⟩

end
end HardPetal.Space
