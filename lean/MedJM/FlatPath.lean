import FlatCharts

namespace HardPetal.Flat
open AmbientTriangle Set Filter Topology
noncomputable section

variable {G : Type} [Group G] {A B : Set V}

variable {X : Type} [TopologicalSpace X] {S T : Set X}
variable {C : Atlas A G} {γ : X → V} {w : X → G}

theorem Frame.extend (u : Frame C γ S w) (s : IsClosed S) (i : C.Ix)
    (x : X) (a : γ x∈C.patch i) :
    ∀ᶠ y in 𝓝[S] x, w y*(C.frame i (γ y))⁻¹=w x*(C.frame i (γ x))⁻¹ := by
  by_cases k : x∈S
  · exact u i x k a
  rw [notMem_closure_iff_nhdsWithin_eq_bot.mp (by rwa [s.closure_eq])]
  simp

theorem Frame.union (u : Frame C γ S w) (v : Frame C γ T w) (s : IsClosed S) (t : IsClosed T) :
    Frame C γ (S∪T) w := by
  intro i x _ b
  rw [nhdsWithin_union,eventually_sup]
  exact ⟨u.extend s i x b,v.extend t i x b⟩

open scoped unitInterval
variable {g : I → V}

theorem next_piece {w : I → G} {a b : I} (u : Frame C g (Icc 0 a) w)
    (l : a≤b) (c : Continuous g) (i : C.Ix) (h : MapsTo g (Icc a b) (C.patch i)) :
    ∃ v, v 0=w 0 ∧ Frame C g (Icc 0 b) v := by
  let f := fun x => (w a*(C.frame i (g a))⁻¹)*C.frame i (g x)
  let v := fun x => if x≤a then w x else f x
  refine ⟨v,ite_eq_left bot_le,?_⟩
  rw [←Icc_union_Icc_eq_Icc (show (0:I)≤a from bot_le) l]
  refine Frame.union (u.change (fun _ b => (ite_eq_left b.2).symm)) ?_ isClosed_Icc isClosed_Icc
  refine (Frame.trivial c i h (w a*(C.frame i (g a))⁻¹)).change ?_
  intro x m
  rcases m.1.eq_or_lt with rfl|e
  · simp [v]
  exact (ite_eq_right e.not_ge).symm

theorem lift (C : Atlas A G) (c : Continuous g) (h : ∀ x, g x∈A) :
    ∃ w : I → G, w 0=1 ∧ Frame C g univ w := by
  obtain ⟨t,t₀,d,⟨n,f⟩,p⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval (fun i => (C.isOpen i).preimage c)
      (fun x _ => mem_iUnion.mpr (C.cover _ (h x)))
  suffices ∀ k, ∃ w : I → G, w 0=1 ∧ Frame C g (Icc 0 (t k)) w by
    simpa only [f n le_rfl,show Icc (0:I) 1=univ from Icc_bot_top] using this n
  intro k
  induction k with
  | zero =>
    obtain ⟨i,a⟩ := p 0
    rw [t₀] at a ⊢
    exact ⟨_,inv_mul_cancel (C.frame i (g 0)),(Frame.trivial c i
      (S:=Icc (0:I) (t (0+1))) a (C.frame i (g 0))⁻¹).mono (Icc_subset_Icc_right bot_le)⟩
  | succ k ih =>
    obtain ⟨w,b,l⟩ := ih
    obtain ⟨i,a⟩ := p k
    obtain ⟨v,e,m⟩ := next_piece l (d k.le_succ) c i a
    exact ⟨v,e.trans b,m⟩

end
end HardPetal.Flat
