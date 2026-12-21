import FlatPath

namespace HardPetal.Flat
open AmbientTriangle Set Filter Topology
noncomputable section

variable {G : Type} [Group G] {A B : Set V}

open scoped unitInterval
variable {C : Atlas A G} {U : Set V} {H : I × V → V} {w : I → V → G}
variable {a b : I} {p : V}

def Good (C : Atlas A G) (U : Set V) (H : I × V → V) (w : I → V → G)
    (t : I) (p : V) :=
  ∀ i, H (t,p)∈C.patch i → ∀ᶠ q in 𝓝[U] p,
    w t q*(C.frame i (H (t,q)))⁻¹=w t p*(C.frame i (H (t,p)))⁻¹

def Tracks (C : Atlas A G) (U : Set V) (H : I × V → V) (w : I → V → G) :=
  ∀ x∈U, Frame C (fun t => H (t,x)) univ (fun t => w t x)

theorem horizontal (T : Tracks C U H w) (p' : p∈U) (l : a≤b) (i : C.Ix)
    (e : ∀ t∈Icc a b, H (t,p)∈C.patch i) :
    w b p*(C.frame i (H (b,p)))⁻¹=w a p*(C.frame i (H (a,p)))⁻¹ :=
  ((T p p').mono (subset_univ _)).same isPreconnected_Icc i (fun t h => e t h)
    (right_mem_Icc.mpr l) (left_mem_Icc.mpr l)

theorem follow (c : Continuous H) (T : Tracks C U H w) (p' : p∈U)
    (l : a≤b) (i : C.Ix) (e : ∀ t∈Icc a b, H (t,p)∈C.patch i)
    (s : Good C U H w a p) : Good C U H w b p := by
  obtain ⟨u,v,_,o,r,k,m⟩ := generalized_tube_lemma (show IsCompact (Icc a b) from isClosed_Icc.isCompact)
    (isCompact_singleton (x:=p)) ((C.isOpen i).preimage c) (by
      rintro ⟨t,q⟩ ⟨a,b⟩
      obtain rfl : q=p := mem_singleton_iff.mp b
      exact e _ a)
  intro j h
  have d := C.constant i j _ (e _ (right_mem_Icc.mpr l)) h
  have y : Continuous (fun q => H (b,q)) := c.comp (continuous_const.prodMk continuous_id)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (o.mem_nhds (k (mem_singleton _))),
    s i (e _ (left_mem_Icc.mpr l)),y.continuousWithinAt.tendsto.eventually d] with q g f z t
  have b' := horizontal T g l i (fun _ a => m (mk_mem_prod (r a) f))
  have h' := horizontal T p' l i e
  have eq (x : V) : w b x*(C.frame j (H (b,x)))⁻¹ =
      w b x*(C.frame i (H (b,x)))⁻¹*(C.frame i (H (b,x))*(C.frame j (H (b,x)))⁻¹) := by
    simp [mul_assoc]
  rw [eq q,eq p,b',h',z,t]


theorem propagate (c : Continuous H) (d : ∀ t x, x∈U → H (t,x)∈A)
    (T : Tracks C U H w) (z : Frame C (fun x => H (0,x)) U (w 0)) :
    Frame C (fun x => H (1,x)) U (w 1) := by
  intro i p e l
  have h : Continuous (fun t => H (t,p)) := c.comp (continuous_id.prodMk continuous_const)
  obtain ⟨t,v,g,⟨n,f⟩,m⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval (fun i => (C.isOpen i).preimage h)
      (fun t _ => mem_iUnion.mpr (C.cover _ (d t p e)))
  have a (k) : Good C U H w (t k) p := by
    induction k with
    | zero => rw [v];exact fun j a => z j p e a
    | succ k ih =>
      obtain ⟨j,r⟩ := m k
      exact follow c T e (g k.le_succ) j (fun _ h => r h) ih
  have u := a n
  rw [f n le_rfl] at u
  exact u i l

/-- Lift a parallel frame through a continuous family in the complement. -/
theorem transport (c : Continuous H) (d : ∀ t x, x∈U → H (t,x)∈A)
    {f : V → G} (z : Frame C (fun x => H (0,x)) U f) :
    ∃ g, Frame C (fun x => H (1,x)) U g := by
  classical
  have at_x (x : V) : ∃ v : I → G, v 0=1 ∧
      (x∈U → Frame C (fun t => H (t,x)) univ v) := by
    by_cases b : x∈U
    · obtain ⟨v,e,h⟩ := lift (g:=fun t => H (t,x)) C
        (c.comp (continuous_id.prodMk continuous_const)) (fun t => d t x b)
      exact ⟨v,e,fun _ => h⟩
    exact ⟨fun _ => 1,rfl,fun t => (b t).elim⟩
  choose v zero k using at_x
  let w := fun t x => f x*v x t
  have a : Tracks C U H w := by
    intro x h i t b m
    filter_upwards [k x h i t b m] with u e
    simp only [w,mul_assoc,e]
  refine ⟨_,propagate c d a ?_⟩
  simpa only [w,zero,mul_one] using z

end
end HardPetal.Flat
