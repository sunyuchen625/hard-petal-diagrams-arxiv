import SpaceMotion

namespace HardPetal.Space
open AmbientTriangle Flat Set Metric Filter Topology Warp CompactSphere
noncomputable section
variable {G : Type} [Group G] {A B S T : Set V} {p q : V} {r R L : ℝ}

structure Level (e : Track R ≃ₜ Track L) : Prop where
  forward : PL e
  backward : PL e.symm
  time : ∀ p, (e p).1=p.1

variable {e : Track R ≃ₜ Track L} {g : Track L ≃ₜ Track r}

theorem Level.symm (k : Level e) : Level e.symm := by
  refine ⟨k.backward,k.forward,fun p => ?_⟩
  rw [←k.time (e.symm p),e.apply_symm_apply]

theorem Level.trans (k : Level e) (h : Level g) : Level (e.trans g) :=
  ⟨k.forward.comp h.forward k.time,h.backward.comp k.backward h.symm.time,
    fun p => (h.time (e p)).trans (k.time p)⟩
theorem Level.id (R : ℝ) : Level (Homeomorph.refl (Track R)) :=
  ⟨PL.identity _,PL.identity _,fun _ => rfl⟩

theorem Level.at (k : Level e) (t : ℝ) (x : S3 R) :
    (t,(e (t,x)).2)=e (t,x) := Prod.ext (k.time (t,x)).symm rfl

def Level.slice (k : Level e) (t : ℝ) : S3 R ≃ₜ S3 L where
  toFun x := (e (t,x)).2
  invFun x := (e.symm (t,x)).2
  left_inv x := by dsimp only;rw [k.at,e.symm_apply_apply]
  right_inv x := by dsimp only;rw [k.symm.at,e.apply_symm_apply]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def move (R : ℝ) (A B : Set V) :=
  ∃ e : Track R ≃ₜ Track R, Level e ∧ (∀ x, e (0,x)=(0,x)) ∧
    (fun x => (e (1,x)).2) '' cap R A=cap R B

theorem move.symm (h : move R A B) : move R B A := by
  obtain ⟨e,k,t,v⟩ := h
  refine ⟨e.symm,k.symm,fun x => e.symm_apply_eq.mpr (t x).symm,?_⟩
  rw [←v,image_image,show (fun x => (e.symm (1,(e (1,x)).2)).2)=id by
    funext x;exact (k.slice 1).symm_apply_apply x,image_id]

theorem move.trans (h : move R A B) (j : move R B S) : move R A S := by
  obtain ⟨e,k,t,v⟩ := h
  obtain ⟨a,b,c,d⟩ := j
  refine ⟨e.trans a,k.trans b,fun x => by rw [Homeomorph.trans_apply,t,c],?_⟩
  rw [show (fun x => ((e.trans a) (1,x)).2)=
      (fun x => (a (1,x)).2) ∘ (fun x => (e (1,x)).2) by
    funext x;rw [Function.comp_apply,k.at,Homeomorph.trans_apply],Set.image_comp,v,d]

theorem move.passes (h : move R A B) (t : 0<R) (c : IsClosed A) (d : IsClosed B)
    (m : Within R A) (n : Within R B) (D : Test G) : Flat.passes D A ↔ Flat.passes D B := by
  obtain ⟨_,k,_,v⟩ := h
  exact match_caps t (k.slice 1) t c d m n v D

theorem special (h : SphereIso R A B) : move R A B := by
  obtain ⟨_,_,e,a,b,t,u,_,v⟩ := h
  exact ⟨e,⟨unrestricted a,unrestricted b,t⟩,u,v⟩

end
end HardPetal.Space
