import WarpSlope

namespace HardPetal.Warp
open AmbientTriangle Vertical Set
noncomputable section

namespace Cutoff

variable {M R : ℝ} {u : Scalar} {G : W → W}

def control (G : W → W) : Scalar := fun w => -size (G w).2
def reduced (M R : ℝ) : Scalar := fun w => localTime M R w.1 w.2

theorem control_pl (h : PLMap G) : PL (control G) :=
  (h.x.abs.hi (h.y.abs.hi h.z.abs)).neg

theorem reduced_pl (M R : ℝ) : PL (reduced M R) :=
  (PL.c 0).hi (PL.time.lo (((PL.c (M+R)).add (PL.x.abs.hi (PL.y.abs.hi PL.z.abs)).neg).scale _))

theorem when_pl (p : PL u) : PL (whenAt u) := (PL.c 0).hi (PL.time.lo p)

theorem timing (h : 0<M) (c : Cut (control G) u M R) (w : W) (s : ℝ) :
    localTime M R w.1 (G (s,w.2)).2=s ↔ whenAt u w=s := by
  obtain ⟨e,d⟩ := c.2 s w
  unfold control at e d
  rw [localTime,whenAt,le_antisymm_iff,le_antisymm_iff]
  simp only [max_le_iff,min_le_iff,le_max_iff,le_min_iff,←le_scale h,←scale_le h,e,d]

def adjust (F : W → W) (g : Scalar) (w : W) : W := (w.1,(F (g w,w.2)).2)

theorem adjust_pl {F : W → W} (h : PLMap F) (p : PL u) : PLMap (adjust F u) := by
  have a : PLMap (fun v : W => (u v,v.2)) := ⟨p,PL.x,PL.y,PL.z⟩
  exact ⟨PL.time,h.x.pre a,h.y.pre a,h.z.pre a⟩

theorem continuous_map {F : W → W} (h : PLMap F) : Continuous F :=
  h.t.cont.prodMk (h.x.cont.prodMk (h.y.cont.prodMk h.z.cont))

variable {F : W ≃ₜ W}

theorem unroll (e : ∀ w, (F w).1=w.1) (s : ℝ) (x : V) :
    (F.symm (s,(F (s,x)).2)).2=x := by
  rw [splitTime F e,F.symm_apply_apply]

theorem undo (e : ∀ w, (F w).1=w.1) (h : 0<M) (c : Cut (control F.symm) u M R) :
    Function.LeftInverse (adjust F.symm (whenAt u)) (adjust F (reduced M R)) := by
  rintro ⟨t,x⟩
  let s := localTime M R t x
  have q : whenAt u (t,(F (s,x)).2)=s :=
    (timing h c _ s).mp (by dsimp only;rw [unroll e])
  refine Prod.ext rfl ?_
  change (F.symm (whenAt u (t,(F (s,x)).2),(F (s,x)).2)).2=x
  rw [q,unroll e]

theorem redo (e : ∀ w, (F w).1=w.1) (h : 0<M) (c : Cut (control F.symm) u M R) :
    Function.RightInverse (adjust F.symm (whenAt u)) (adjust F (reduced M R)) := by
  rintro ⟨t,y⟩
  let s := whenAt u (t,y)
  have q : localTime M R t (F.symm (s,y)).2=s := (timing h c (t,y) s).mpr rfl
  refine Prod.ext rfl ?_
  change (F (localTime M R t (F.symm (s,y)).2,(F.symm (s,y)).2)).2=y
  rw [q]
  exact unroll (invLevel _ e) s y

end Cutoff

end
end HardPetal.Warp
