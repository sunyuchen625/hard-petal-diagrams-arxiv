import AngularBand

namespace HardPetal.Angular
open AmbientTriangle Set Filter Topology Petal Flat Zone
noncomputable section

variable {G : Type} [Group G] {n i j k : ℕ} {x y z : Plane} {K : Set V} {u v : V → G} {a : ℕ → G}
variable {w : Word} {p q : V} {b : ℕ}

theorem Legal.free (f : Legal w n) (b : ℕ) : band n b ⊆ (curve w)ᶜ := by
  intro p t e
  rw [f.real,display] at e
  simp only [Board.slots,mem_iUnion,mem_Iio] at e
  obtain ⟨i,g,d⟩ := e
  obtain ⟨r,s,⟨_,_,_,_,m⟩,a,u⟩ := (on_petal ..).mp d
  have c (j) : p.2.1≠Board.heights w j := by
    have e := compare t (level w j)
    change p.2.1≠(level w j:ℝ)
    rw [ne_iff_lt_or_gt,e.1,e.2]
    exact or_comm.mp (em _)
  rcases m with rfl|rfl|rfl
  · exact c i (by simpa [Vertical.blend] using u)
  · have v := t.1
    rw [a] at v
    exact (near_ray f.depth g _ _ v).false
  exact c (i+1) (by simpa [Vertical.blend] using u)

theorem Legal.apex (f : Legal w n) (l : i<N n) : Petal.apex n i∈curve w := by
  obtain ⟨k,g,e⟩ := List.mem_iff_getElem.mp (f.valid.perm_range.mem_iff.mpr
    (List.mem_range.mpr (show i<w.length by rw [f.width];exact l)))
  have t : Board.heights w k=i := (Board.height_at g).trans (by rw [e])
  rw [f.real,display,←t]
  exact mem_iUnion₂.mpr ⟨_,show k<N n from f.width ▸ g,start_at ..⟩

theorem Legal.central (f : Legal w n) (e : p∈curve w) (t : proj n p=0) :
    ∃ i<N n, p=Petal.apex n i := by
  rw [f.real] at e
  have m : Board.Row (N n) (Board.heights w) := f.width ▸ Board.row_height f.valid
  obtain ⟨j,h⟩ := show p∈Set.range (fun i : Fin (N n) => Petal.apex n (Board.heights w i)) by
    rw [←center f.depth m];exact ⟨e,t⟩
  exact ⟨level w j,lt_of_lt_of_eq (Board.height_index f.valid j) f.width,h.symm⟩

theorem Legal.right (f : Legal w n) (g : 0<b) (l : b<N n) (s : p∈band n b)
    (m : p∈Flat.up (curve w) ∨ p∈down (curve w)) : proj n p≠0 := by
  intro e
  have c (i : ℕ) := (align n (p:=p) (q:=Petal.apex n i)).mpr
    (e.trans (projected ..).symm)
  rcases m with a|a
  · exact s.2.2.not_ge (Flat.top.mp a _ (f.apex l) (c _)).le
  exact (compare s 0).2.mp (low.mp a _ (f.apex (by omega : 0<N n)) (c _)) g

theorem Legal.windows (f : Legal w n) (t : p∈(curve w)ᶜ) :
    p∈Flat.up (curve w) ∨ p∈down (curve w) ∨ ∃ b, 0<b ∧ b<N n ∧ p∈band n b := by
  by_cases e : proj n p=0
  · have sep (i) (l : i<N n) : p.2.1≠(i:ℝ) := by
      intro g
      have a := (align n).mpr (e.trans (projected n (i:ℝ)).symm)
      exact t ((show p=Petal.apex n i from Prod.ext a.1 (Prod.ext g a.2)).symm ▸ f.apex l)
    by_cases d : p.2.1<0
    · right;left;rw [low]
      intro q m u
      obtain ⟨i,_,rfl⟩ := f.central m (((align n).mp u).symm.trans e)
      exact d.trans_le (Nat.cast_nonneg _)
    by_cases z : ∃ i<N n, p.2.1<(i:ℝ)
    · classical
      let b := Nat.find z
      obtain ⟨g,r⟩ : b<N n ∧ p.2.1<(b:ℝ) := Nat.find_spec z
      have j : 0<b := Nat.pos_of_ne_zero (by intro h;rw [h,Nat.cast_zero] at r;exact d r)
      have u : b-1<N n := by omega
      have v : ¬p.2.1<((b-1:ℕ):ℝ) :=
        fun a => (Nat.find_min z (show b-1<b by omega)) ⟨u,a⟩
      have y := lt_of_le_of_ne (le_of_not_gt v) (Ne.symm (sep _ u))
      rw [Nat.cast_sub j,Nat.cast_one] at y
      exact .inr (.inr ⟨b,j,g,by rw [band,mem_ofPred_eq,e];exact ⟨by norm_num,y,r⟩⟩)
    left;rw [Flat.top]
    intro q m u
    obtain ⟨i,g,rfl⟩ := f.central m (((align n).mp u).symm.trans e)
    exact lt_of_le_of_ne (le_of_not_gt (fun l => z ⟨i,g,l⟩)) (sep _ g).symm
  have a : p∈Flat.away n 0 := by
    by_contra g
    change ¬(p.1≠(n:ℝ) ∨ p.2.2≠0) at g
    push Not at g
    exact e (by simp [proj,g])
  exact (Flat.outside f.simple ⟨t,a⟩).imp_right Or.inl

end
end HardPetal.Angular
