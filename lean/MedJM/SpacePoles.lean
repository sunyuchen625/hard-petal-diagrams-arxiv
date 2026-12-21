import SpaceBack

namespace HardPetal.Space
open AmbientTriangle Flat Set Metric Filter Topology Warp CompactSphere
noncomputable section
variable {G : Type} [Group G] {A B S T : Set V} {p q : V} {r R L : ℝ}

variable (h : 0<R) (e : S3 R ≃ₜ S3 L)

def keep (A : Set V) := Aᶜ ∩ (e ∘ chart h) ⁻¹' screen L
def through : V → V := project ∘ e ∘ chart h

theorem keep_open (o : IsClosed A) : IsOpen (keep h e A) :=
  o.isOpen_compl.inter ((exposed L).preimage (e.continuous.comp (chart_cont h)))

theorem missing : ((e ∘ chart h) ⁻¹' (screen L)ᶜ).Subsingleton := by
  intro x a y b
  have d := congrArg project (e.injective (missed L a b))
  rw [unpack,unpack] at d
  exact d

theorem punctured_iff (o : IsClosed A) (D : Test G) :
    accepts D (keep h e A) ↔ passes D A := by
  by_cases a : ∃ p, e (chart h p)∉screen L
  · obtain ⟨p,m⟩ := a
    have y : keep h e A=remove Aᶜ p := by
      ext q
      refine and_congr_right fun _ => ?_
      exact ⟨fun g (r : q=p) => m (r ▸ g),fun z => by_contra fun b => z (missing h e b m)⟩
    rw [y];exact punctured o.isOpen_compl _ _
  push Not at a
  rw [show keep h e A=Aᶜ from inter_eq_self_of_subset_left (fun q _ => a q)]
  rfl

theorem through_cont (g : 0<L) :
    ContinuousOn (through h e) (keep h e A) :=
  (project_cont g).comp (e.continuous.comp (chart_cont h)).continuousOn
    (show MapsTo (e ∘ chart h) (keep h e A) (screen L) from fun _ b => b.2)

theorem returns (g : 0<L) (x : p∈keep h e A) :
    e.symm (chart g (through h e p))=chart h p := by
  rw [through,Function.comp_apply,Function.comp_apply,pack g (x:=e (chart h p)) x.2,e.symm_apply_apply]

theorem exchange (g : 0<L) (m : Within R A) (n : Within L B)
    (v : e '' cap R A=cap L B) :
    MapsTo (through h e) (keep h e A) (keep g e.symm B) := by
  intro p x
  have z := returns h e g x
  refine ⟨?_,show e.symm (chart g (through h e p))∈screen R by rw [z];exact seen ..⟩
  intro k
  have y := (cap_at g n).mpr k
  rw [←v] at y
  obtain ⟨q,u,t⟩ := y
  rw [←t,e.symm_apply_apply] at z
  exact x.1 ((cap_at h m).mp (z ▸ u))

include h in
theorem match_caps (g : 0<L) (o : IsClosed A) (u : IsClosed B)
    (m : Within R A) (n : Within L B) (v : e '' cap R A=cap L B) (D : Test G) :
    passes D A ↔ passes D B := by
  have y : e.symm '' cap L B=cap R A := by rw [←v,image_image];simp
  have k : Charts (through h e) (through g e.symm) (keep h e A) (keep g e.symm B) :=
    ⟨keep_open h e o,keep_open g e.symm u,through_cont h e g,through_cont g e.symm h,
      exchange h e g m n v,exchange g e.symm h n m y,
      fun _ x => congrArg project (returns h e g x) |>.trans (unpack h _),
      fun _ x => congrArg project (returns g e.symm h x) |>.trans (unpack g _)⟩
  rw [←punctured_iff h e o D,←punctured_iff g e.symm u D]
  exact ⟨carry D k.rev,carry D k⟩

end
end HardPetal.Space
