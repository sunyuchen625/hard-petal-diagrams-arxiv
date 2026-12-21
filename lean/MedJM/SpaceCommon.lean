import SpaceBox

namespace HardPetal.Space
open AmbientTriangle Flat Set Metric Filter Topology Warp CompactSphere
noncomputable section
variable {G : Type} [Group G] {A B S T : Set V} {p q : V} {r R L : ℝ}

theorem Resize.image (h : Resize r R L) (i : interior r A) :
    h.change '' CompactSphere.cap R A=CompactSphere.cap L A := by
  ext x
  exact ⟨by rintro ⟨y,t,rfl⟩;exact h.cap i y t,fun t =>
    ⟨_,h.symm.cap i x t,h.symm.restore x⟩⟩

theorem promote (h : Resize r R L) (a : interior r A) (b : interior r B) (k : move R A B) :
    move L A B := by
  obtain ⟨e,d,t,u⟩ := k
  let f := h.symm.motion
  let g := h.motion
  have c (z : ℝ) (x : S3 L) : f (z,x)=(z,h.symm.change x) := rfl
  have j (p : Track R) : g p=(p.1,h.change p.2) := rfl
  refine ⟨(f.trans e).trans g,(h.symm.level.trans d).trans h.level,?_,?_⟩
  · intro x
    rw [Homeomorph.trans_apply,Homeomorph.trans_apply,c,t,j]
    exact Prod.ext rfl (h.symm.restore x)
  rw [show (fun x => (((f.trans e).trans g) (1,x)).2)=
    h.change ∘ (fun x => (e (1,x)).2) ∘ h.symm.change from rfl,
    Set.image_comp,Set.image_comp,h.symm.image a,u,h.image b]

theorem margin (a : IsCompact A) (b : IsCompact B) (h : 0<R)
    (m : Within R A) (n : Within R B) : ∃ r, 0≤r ∧ r<R ∧ interior r A ∧ interior r B := by
  have t : Continuous Cutoff.size := by unfold Cutoff.size;fun_prop
  obtain ⟨x,l,k⟩ := ((a.union b).insert (0:V)).exists_isMaxOn (insert_nonempty ..) t.continuousOn
  have j : Cutoff.size x<R := by
    rcases l with rfl|(e|e)
    · simpa [Cutoff.size] using h
    · exact m _ e
    exact n _ e
  exact ⟨_,by rw [←norm_size];exact norm_nonneg x,j,fun y e => k (.inr (.inl e)),
    fun y e => k (.inr (.inr e))⟩

def Spherical (A B : Set V) := ∃ R, 0<R ∧ Within R A ∧ Within R B ∧ move R A B

theorem Spherical.eventual (x : Spherical A B) (a : IsCompact A) (b : IsCompact B) :
    ∃ R, 0<R ∧ ∀ L≥R, Within L A ∧ Within L B ∧ move L A B := by
  obtain ⟨R,h,m,n,k⟩ := x
  obtain ⟨r,c,d,u,v⟩ := margin a b h m n
  exact ⟨R,h,fun L e => ⟨fun y g => (m y g).trans_le e,fun y g => (n y g).trans_le e,
    promote ⟨c,d,d.trans_le e⟩ u v k⟩⟩

theorem Spherical.trans (x : Spherical A B) (y : Spherical B S)
    (a : IsCompact A) (b : IsCompact B) (c : IsCompact S) : Spherical A S := by
  obtain ⟨r,h,f⟩ := x.eventual a b
  obtain ⟨s,_,g⟩ := y.eventual b c
  obtain ⟨m,_,u⟩ := f (max r s) (le_max_left ..)
  obtain ⟨_,n,v⟩ := g (max r s) (le_max_right ..)
  exact ⟨_,h.trans_le (le_max_left ..),m,n,u.trans v⟩

theorem Spherical.symm (x : Spherical A B) : Spherical B A := by
  obtain ⟨r,h,m,n,k⟩ := x
  exact ⟨r,h,n,m,k.symm⟩

theorem realized (j : IsCompact A) (x : Iso A B) : Spherical A B := by
  obtain ⟨r,p,t⟩ := transfer j x
  have g := t r le_rfl
  exact ⟨r,p,g.1,g.2.1,special g⟩

end
end HardPetal.Space
