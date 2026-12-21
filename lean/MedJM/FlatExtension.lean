import FlatAction

namespace HardPetal.Flat
open AmbientTriangle Set Filter Topology
noncomputable section

variable {G : Type} [Group G] {A B : Set V}

variable {S : Set V} {Y : Type} {C : Atlas A G} {r : Action G Y}

def Thick (A S : Set V) :=
  ∀ x∈A, ∀ U, IsOpen U → x∈U → ∃ T, IsOpen T ∧ x∈T ∧ T⊆U ∧ IsConnected (T∩S)

theorem Thick.dense (d : Thick A S) {x : V} (h : x∈A) : (𝓝[S] x).NeBot := by
  apply mem_closure_iff_nhdsWithin_neBot.mp
  rw [mem_closure_iff]
  intro U o k
  obtain ⟨T,_,_,s,⟨a,b,c⟩,_⟩ := d x h U o k
  exact ⟨a,s b,c⟩

def Near (C : Atlas A G) (r : Action G Y) (S : Set V) (f : V → Y) (x : V) (a : Y) :=
  ∀ i, x∈C.patch i → ∀ᶠ y in 𝓝[S] x, r (C.frame i y) (f y)=r (C.frame i x) a

theorem value {f : V → Y} (d : Thick A S)
    (k : ∀ i, Local (C.patch i ∩ S) (fun x => r (C.frame i x) (f x))) (x : V) :
    ∃ a, Near C r S f x a := by
  by_cases e : x∈A
  · obtain ⟨i,h⟩ := C.cover x e
    obtain ⟨U,o,b,s,⟨u,h'⟩,g⟩ := d x e _ (C.isOpen i) h
    let a := r (C.frame i u) (f u)
    have m : ∀ᶠ y in 𝓝[S] x, r (C.frame i y) (f y)=a := by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (o.mem_nhds b)] with y l v
      have t : U ∩ S ⊆ C.patch i ∩ S := inter_subset_inter s Subset.rfl
      exact (show Local (U∩S) (fun z => r (C.frame i z) (f z)) from
        fun _ w => (k i _ (t w)).filter_mono (nhdsWithin_mono _ t)).equal g ⟨v,l⟩ h'
    refine ⟨(r (C.frame i x)).symm a,?_⟩
    intro j l
    filter_upwards [m,(C.constant j i x l h).filter_mono nhdsWithin_le_nhds] with y v w
    have p (z : V) (a : Y) : r (C.frame j z) a =
        r (C.frame j z*(C.frame i z)⁻¹) (r (C.frame i z) a) := by
      rw [←Equiv.Perm.mul_apply,←map_mul];simp
    rw [p x,p y,v,w,Equiv.apply_symm_apply]
  exact ⟨f x,fun i h => (e (C.inside i h)).elim⟩

theorem extend {f : V → Y} (d : Thick A S)
    (k : ∀ i, Local (C.patch i ∩ S) (fun x => r (C.frame i x) (f x))) : Has C r := by
  choose g h using value d k
  refine ⟨g,?_⟩
  intro i x a
  have q := eventually_eventually_nhds.mpr (eventually_nhdsWithin_iff.mp (h x i a))
  filter_upwards [self_mem_nhdsWithin,q.filter_mono nhdsWithin_le_nhds] with y b e
  have := d.dense (C.inside _ b)
  obtain ⟨_,u,v⟩ := ((h y i b).and (eventually_nhdsWithin_iff.mpr e)).exists
  exact u.symm.trans v

end
end HardPetal.Flat
