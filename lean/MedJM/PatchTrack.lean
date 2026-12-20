import PatchMotion

namespace HardPetal.Motion
open AmbientTriangle AmbientTriangle.Disk Fill Atlas Set
noncomputable section

variable {S : Type*} [TopologicalSpace S]
variable {c : Placement S} {u : Patch c} {h : S ≃ₜ S}

def fromPair (u : Patch c) : Param × Q ⊕ Param × Q → Param × S :=
  Sum.elim (Prod.map id u.loc) (Prod.map id u.rest)

theorem pair_quotient [T2Space S] (u : Patch c) : Topology.IsQuotientMap (fromPair u) := by
  have cont : Continuous (fromPair u) :=
    continuous_sum_dom.mpr ⟨continuous_id.prodMap u.cont,continuous_id.prodMap u.cout⟩
  apply cont.isClosedMap.isQuotientMap cont
  rintro ⟨a,x⟩
  rcases u.covers x with ⟨p,rfl⟩|⟨p,rfl⟩
  · exact ⟨.inl (a,p),rfl⟩
  · exact ⟨.inr (a,p),rfl⟩

theorem stepCont [T2Space S] (f : Fixed u h) (r : Regular c h) :
    Continuous fun v : Param × S => step f r v.1.1.val v.1.2.val v.2 := by
  apply (pair_quotient u).continuous_iff.mpr
  apply continuous_sum_dom.mpr
  change (Continuous fun v : Param × Q => step f r v.1.1.val v.1.2.val (u.loc v.2)) ∧
    (Continuous fun v : Param × Q => step f r v.1.1.val v.1.2.val (u.rest v.2))
  simp only [inDisk,inRest]
  exact ⟨u.cont.comp (diskCont (half f r)),u.cout.comp continuous_snd⟩

theorem undo (f : Fixed u h) (r : Regular c h) (t z : ℝ) (x : S) :
    step f.symm r.symm t z (step f r t z x) = x := by
  rcases u.covers x with ⟨p,rfl⟩|⟨p,rfl⟩
  · rw [inDisk,inDisk]
    exact congrArg u.loc (Subtype.ext (cone_left (half f r) _ _))
  · rw [inRest,inRest]

theorem atStart (f : Fixed u h) (r : Regular c h) {t : ℝ} (a : t≤0) (z : ℝ) (x : S) :
    step f r t z x = x := by
  rcases u.covers x with ⟨p,rfl⟩|⟨p,rfl⟩
  · rw [inDisk]
    exact congrArg u.loc (Subtype.ext (congrArg xy
      (starts (plane f) (put t z p) (a.trans (by norm_num)))))
  · exact inRest _ _ _ _ _

theorem atEnd (f : Fixed u h) (r : Regular c h) {z : ℝ} (a : |z|≤1) (x : S) :
    step f r 1 z x = h x := by
  rcases u.covers x with ⟨p,rfl⟩|⟨p,rfl⟩
  · rw [inDisk,←atLoc f p]
    exact congrArg u.loc (Subtype.ext ((congrArg xy
      (ends (plane f) p.property a)).trans (atPlane f p)))
  · rw [inRest,f _]

theorem atRest (f : Fixed u h) (r : Regular c h) {z : ℝ} (a : 2≤|z|) (t : ℝ) (x : S) :
    step f r t z x = x := by
  rcases u.covers x with ⟨p,rfl⟩|⟨p,rfl⟩
  · rw [inDisk]
    exact congrArg u.loc (Subtype.ext (congrArg xy (off (plane f) (put t z p) a)))
  · exact inRest _ _ _ _ _

theorem equalParam (f : Fixed u h) (r : Regular c h) {t z t' z' : ℝ}
    (e : rho t z=rho t' z') (x : S) : step f r t z x=step f r t' z' x := by
  rcases u.covers x with ⟨p,rfl⟩|⟨p,rfl⟩
  · rw [inDisk,inDisk]
    apply congrArg u.loc
    apply Subtype.ext
    exact congrArg (fun a => cone (plane f) a p.val) e
  · rw [inRest,inRest]

end
end HardPetal.Motion
#print axioms HardPetal.Motion.stepCont
