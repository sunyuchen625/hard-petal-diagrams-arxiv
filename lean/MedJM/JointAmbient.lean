import JointDisk

namespace HardPetal.Joint
open AmbientTriangle Motion Atlas Fill
noncomputable section

/-- The linear restrictions defining the slab and its two outsides. -/
theorem centre : Cell (fun _ z _ => |z|≤2) := by
  have a := (Cell.half ((Aff.c 2).sum Aff.z)).inter
    (Cell.half ((Aff.c 2).sum (.mul (-1) Aff.z)))
  convert a using 1
  funext t z x
  apply propext
  simp only [abs_le]
  grind

theorem ends : Pieces (fun _ z u v => 2≤|z| ∧ u=v) := by
  have a := restricted (Cell.half ((Aff.c (-2)).sum Aff.z))
  have b := restricted (Cell.half ((Aff.c (-2)).sum (.mul (-1) Aff.z)))
  apply (a.or b).change
  intro t z x y
  simp only [abs_eq_max_neg,le_max_iff]
  grind

variable {S : Type*} [TopologicalSpace S] {c : Placement S} {h : S ≃ₜ S} {a : Track h}

/-- A finite piecewise affine description in the space-time subspace.
Each piece that contains the input must give exactly the displayed
output. The first two coordinates, time and level, are unchanged. -/
def AmbientPL (e : Universe c → Universe c) :=
  ∃ r : Rel, Pieces r ∧ ∀ x : Universe c, (e x).1=x.1 ∧
    (e x).2.val.1=x.2.val.1 ∧ ∀ y, r x.1.val x.2.val.1 (0,x.2.val.2) y ↔
      (0,(e x).2.val.2)=y

theorem extend {f : ℝ → ℝ → S → S} (l : linearTrack c f)
    (m : ∀ t z, 2 ≤ |z| → ∀ v, f t z v=v)
    {e : Universe c → Universe c}
    (p : ∀ t z v, e (t,surface c z v)=(t,surface c z (f t.val z.val v))) :
    AmbientPL e := by
  refine ⟨_,(Pieces.cut l centre).or ends,?_⟩
  intro x
  obtain ⟨⟨⟨t,z⟩,v⟩,rfl⟩ := chart_onto c x
  unfold chart
  rw [p]
  refine ⟨rfl,rfl,?_⟩
  intro y
  change (|z.val|≤2 ∧ ∃ w, tag c w=(0,(surface c z v).val.2) ∧ tag c (f t.val z.val w)=y) ∨
    2≤|z.val| ∧ (0,(surface c z v).val.2)=y ↔ (0,(surface c z (f t.val z.val v)).val.2)=y
  constructor
  · rintro (⟨i,w,k,rfl⟩|⟨i,rfl⟩)
    · rw [slab c i] at k ⊢
      obtain rfl := tag_inj c (show tag c w=tag c v from k)
      rfl
    · rw [m _ _ i]
  · rintro rfl
    rcases le_total |z.val| 2 with i|i
    · rw [slab c i,slab c i]
      exact .inl ⟨i,v,rfl,rfl⟩
    · rw [m _ _ i]
      exact .inr ⟨i,rfl⟩

structure Jointly (c : Placement S) (a : Track h) : Prop where
  fwd : linearTrack c (fun t z x => a.act t z x)
  bwd : linearTrack c (fun t z x => (a.act t z).symm x)

theorem onShell (b : Jointly c a) (A : Action c a) :
    AmbientPL A.move ∧ AmbientPL A.move.symm := by
  refine ⟨extend b.fwd a.outside A.formula,extend b.bwd ?_ A.backward⟩
  intro t z hz v
  exact (a.act t z).symm_apply_eq.mpr (a.outside t z hz v).symm

theorem Jointly.thenDo {k : S ≃ₜ S} {b : Track k} (x : Jointly c a) (y : Jointly c b) :
    Jointly c (a.thenDo b) := ⟨x.fwd.comp y.fwd,y.bwd.comp x.bwd⟩

theorem disk [T2Space S] {u : Patch c} (f : Fixed u h) (r : Regular c h)
    (b : Fits c sq u.rest) : Jointly c (motion f r) :=
  ⟨patch f r b,patch f.symm r.symm b⟩

end
end HardPetal.Joint
#print axioms HardPetal.Joint.onShell
