import LiftScale

namespace HardPetal.Vertical
open AmbientTriangle Motion Atlas Set
noncomputable section

variable {S : Type*} [TopologicalSpace S] {c : Placement S} {f : Fibre}

def warp (f : Fibre) (t : ℝ) (p : W) : W :=
  (f.up t p.2.1 p.2.2.1 p.1,p.2)

theorem stopped (s : Stopped f) (t : ℝ) (w : W) (h : t=0 ∨ 1≤|w.1|) :
    warp f t w=w := Prod.ext (s t _ _ _ h) rfl

def level (z : ℝ) (a : |z|≤1) : Level :=
  ⟨z,abs_le.mp (a.trans (by norm_num : (1:ℝ) ≤ 3))⟩

theorem inSlab (s : Stopped f) (t : ℝ) (x : S) {z : Level} (a : |z.val|≤1) :
    warp f t (surface c z x).val =
      (surface c (level _ (s.keep a t (c.pos x).1 (c.pos x).2.1)) x).val := by
  rw [slab c (a.trans (by norm_num)),slab c ((s.keep a _ _ _).trans (by norm_num))]
  rfl

theorem retains (s : Stopped f) (t : ℝ) (p : Shell c) :
    warp f t p.val∈range (embedded c) := by
  obtain ⟨_,⟨⟨z,x⟩,rfl⟩⟩ := p
  rcases le_total 1 |z.val| with h|h
  · rw [stopped s t _ (.inr h)]
    exact mem_range_self _
  · exact ⟨_,(inSlab (c:=c) s t x h).symm⟩

def raise (s : Stopped f) (x : Universe c) : Universe c :=
  (x.1,⟨warp f x.1.val x.2.val,retains s _ _⟩)

theorem raise_undo (s : Stopped f) (x : Universe c) : raise s.rev (raise s x)=x :=
  Prod.ext rfl (Subtype.ext (Prod.ext (cancel f _ _ _ _) rfl))

theorem raise_cont (s : Stopped f) : Continuous (raise (c:=c) s) := by
  have a : Continuous (fun x : Universe c => x.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have b : Continuous (fun x : Universe c => x.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have i := a.prodMk ((continuous_fst.comp (continuous_snd.comp b)).prodMk
    ((continuous_fst.comp (continuous_snd.comp (continuous_snd.comp b))).prodMk
      (continuous_fst.comp b)))
  exact continuous_fst.prodMk (((f.fp.cont.comp i).prodMk
    (continuous_snd.comp b)).subtype_mk _)

def act (s : Stopped f) : Universe c ≃ₜ Universe c where
  toFun := raise s
  invFun := raise s.rev
  left_inv := raise_undo s
  right_inv := raise_undo s.rev
  continuous_toFun := raise_cont s
  continuous_invFun := raise_cont s.rev

theorem begins (s : Stopped f) (x : Shell c) : act s (zeroT,x)=(zeroT,x) :=
  Prod.ext rfl (Subtype.ext (stopped s _ _ (.inl rfl)))

theorem finishes (s : Stopped f) (x : S) {z w : ℝ} (a : |z|≤1) (b : |w|≤1)
    (k : f.up 1 (c.pos x).1 (c.pos x).2.1 z=w) :
    act s (oneT,surface c (level z a) x)=(oneT,surface c (level w b) x) := by
  refine Prod.ext rfl (Subtype.ext ?_)
  change warp f 1 (surface c (level z a) x).val = (surface c (level w b) x).val
  rw [slab c (a.trans (by norm_num)),slab c (b.trans (by norm_num))]
  exact Prod.ext k rfl

end
end HardPetal.Vertical
