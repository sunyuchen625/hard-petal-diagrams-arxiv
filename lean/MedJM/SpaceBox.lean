import SpaceResize

namespace HardPetal.Space
open AmbientTriangle Flat Set Metric Filter Topology Warp CompactSphere
noncomputable section
variable {G : Type} [Group G] {A B S T : Set V} {p q : V} {r R L : ℝ}

open Joint
def combine (a b c d : AmbientTriangle.Piece) : Joint.Piece where
  dom _ _ x := a.contains x ∧ b.contains x ∧ c.contains x ∧ d.contains x
  formula _ _ x := (a.affine.val x,b.affine.val x,c.affine.val x,d.affine.val x)
  region := (Cell.poly a.halfspaces).inter ((Cell.poly b.halfspaces).inter
    ((Cell.poly c.halfspaces).inter (Cell.poly d.halfspaces)))
  linear := ⟨.form _,.form _,.form _,.form _⟩

theorem static {g : W → W} (h : PolyhedralMap g) : Pieces (fun _ _ x y => g x=y) := by
  obtain ⟨⟨k,a,u⟩,⟨l,b,v⟩,⟨m,c,w⟩,n,d,p⟩ := h
  refine ⟨k.flatMap (fun i => l.flatMap (fun j => m.flatMap
    (fun s => n.map (combine i j s)))),?_⟩
  intro t z x y
  simp only [List.mem_flatMap,List.mem_map]
  constructor
  · intro e
    obtain ⟨i,a',s⟩ := a x
    obtain ⟨j,b',q⟩ := b x
    obtain ⟨o,c',r⟩ := c x
    obtain ⟨f,d',t⟩ := d x
    refine ⟨_,⟨i,a',j,b',o,c',f,d',rfl⟩,⟨s,q,r,t⟩,?_⟩
    rw [←e]
    exact (Prod.ext (u i a' _ s)
      (Prod.ext (v j b' _ q) (Prod.ext (w o c' _ r) (p f d' _ t)))).symm
  rintro ⟨_,⟨i,a',j,b',o,c',f,d',rfl⟩,⟨s,q,r,t⟩,e⟩
  rw [←e]
  exact Prod.ext (u i a' _ s)
    (Prod.ext (v j b' _ q) (Prod.ext (w o c' _ r) (p f d' _ t)))

def Resize.change (h : Resize r R L) (x : S3 R) : S3 L := ⟨box r R L x.val,h.maps x⟩

theorem Resize.restore (h : Resize r R L) (x : S3 R) : h.symm.change (h.change x)=x := by
  apply Subtype.ext
  simp [change,box,h.recover]

theorem box_cont (h : Resize r R L) : Continuous h.change := by
  unfold Resize.change box resize cutAt
  fun_prop

def Resize.map (h : Resize r R L) : S3 R ≃ₜ S3 L :=
  ⟨⟨h.change,h.symm.change,h.restore,h.symm.restore⟩,box_cont h,box_cont h.symm⟩

def Resize.motion (h : Resize r R L) : Track R ≃ₜ Track L :=
  (Homeomorph.refl ℝ).prodCongr h.map

theorem Resize.level (h : Resize r R L) : Level h.motion :=
  ⟨⟨_,static (box_pl r R L).polyhedral,fun _ _ _ => Iff.rfl⟩,
   ⟨_,static (box_pl r L R).polyhedral,fun _ _ _ => Iff.rfl⟩,fun _ => rfl⟩

def interior (r : ℝ) (A : Set V) := ∀ p∈A, Cutoff.size p≤r

theorem Resize.cap (h : Resize r R L) (i : interior r A) (x : S3 R)
    (v : x∈CompactSphere.cap R A) : h.change x∈CompactSphere.cap L A := by
  obtain ⟨t,g⟩ := v
  have a := i _ g
  simp only [Cutoff.size,max_le_iff] at a
  change resize r R L x.val.1=L ∧
    (resize r R L x.val.2.1,resize r R L x.val.2.2.1,resize r R L x.val.2.2.2)∈A
  rw [t,h.ends,same _ _ a.1,same _ _ a.2.1,same _ _ a.2.2]
  exact ⟨rfl,g⟩

end
end HardPetal.Space
